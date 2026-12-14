// Shared JS host. Rust recognizes syntax on UTF-8 slices, this layer owns
// growable state, resolves containers and delimiters, and serializes HTML.
import { decodeHTMLStrict } from "entities/lib/decode.js";
import encode from "mdurl/encode.js";

const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { ignoreBOM: true });
const entities = /&(?:#\d{1,7}|#[xX][a-fA-F0-9]{1,6}|[a-zA-Z][a-zA-Z0-9]+);/g;
const escape = (s) =>
  s.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;").replaceAll('"', "&quot;");
const unescape = (s) => s.replace(entities, decodeHTMLStrict).replace(/\\([!-/:-@[-\x60{-~])/g, "$1");
const key = (s) => s.trim().replace(/\s+/g, " ").toLowerCase().toUpperCase();
const tag = (name, body) => "<" + name + ">" + body + "</" + name + ">\n";
const limit = 32;

function destination(raw) {
  const match = raw
    .trim()
    .match(/^(?:<([^<>\n]*)>|([^ \t\n<>]*))(?:[ \t\n]+(?:"((?:[^"\\]|\\.)*)"|'([^']*)'|\(([^()]*)\)))?$/);
  if (!match) return;
  const [, angle, url, double, single, parens] = match;
  const title = double ?? single ?? parens;
  return (
    escape(encode(unescape(angle ?? url))) +
    '"' +
    (title === undefined ? "" : ' title="' + escape(unescape(title)) + '"')
  );
}

// Resolve left/right-flanking runs, including a shared opener/closer.
// An intervening unmatched opener cannot cross a newly formed pair.
function delimiter(stack, out, mark, before, after) {
  const punct = (c) => /[\p{P}\p{S}]/u.test(c);
  const white = (c) => !c || /\s/.test(c);
  const left = !white(after) && (!punct(after) || white(before) || punct(before));
  const right = !white(before) && (!punct(before) || white(after) || punct(after));
  const star = mark[0] === "*";
  const opens = left && (star || !right || punct(before));
  const closes = right && (star || !left || punct(after));
  const original = mark.length;
  if (closes) {
    for (let i = stack.length - 1; i >= 0 && mark; i--) {
      const a = stack[i];
      if (a.char !== mark[0]) continue;
      if ((a.closes || opens) && (original + a.original) % 3 === 0 && (original % 3 || a.original % 3))
        continue;
      stack.length = i + 1;
      while (a.count && mark) {
        const n = Math.min(2, a.count, mark.length);
        const name = n === 2 ? "strong" : "em";
        a.count -= n;
        mark = mark.slice(n);
        out[a.pos] = out[a.pos].slice(0, a.count) + "<" + name + ">" + out[a.pos].slice(a.count + n);
        out.push("</" + name + ">");
      }
      if (!a.count) stack.pop();
    }
  }
  if (opens && mark) stack.push({ char: mark[0], pos: out.length, count: mark.length, original, closes });
  out.push(mark);
}

function spans(api, refs, source, depth = 0) {
  if (depth >= limit) return escape(source);
  const bytes = encoder.encode(source);
  const slice = (a, b) => decoder.decode(bytes.subarray(a, b));
  const out = [],
    stack = [];
  for (let i = 0; i < bytes.length; ) {
    const { kind, start, end, next, arg } = api.inline(bytes, i);
    if (!(i < next && next <= bytes.length)) throw Error("Invalid span");
    const body = slice(start, end);
    let resume = next;
    switch (kind) {
      case 0:
        out.push(escape(body));
        break;
      case 1:
        out.push("<br />\n");
        break;
      case 8:
        out.push("\n");
        break;
      case 2: {
        let code = body.replaceAll("\n", " ");
        if (code.startsWith(" ") && code.endsWith(" ") && /[^ ]/.test(code)) code = code.slice(1, -1);
        out.push("<code>" + escape(code) + "</code>");
        break;
      }
      case 3:
        delimiter(stack, out, body, slice(Math.max(0, i - 4), i).at(-1), slice(next, next + 4).at(0));
        break;
      case 4: {
        const email = /^[\w.!#$%&'*+/=?^{}|~\x60-]+@[\w.-]+$/.test(body);
        if (email || /^[a-z][a-z\d+.-]{1,31}:[^\s<>]*$/i.test(body)) {
          out.push(
            '<a href="' + (email ? "mailto:" : "") + escape(encode(body)) + '">' + escape(body) + "</a>",
          );
        } else if (completeTag.test("<" + body + ">") || /^(?:!--.*|\?.*\?|![A-Z].*)$/is.test(body)) {
          out.push("<" + body + ">");
        } else {
          out.push("&lt;");
          resume = i + 1;
        }
        break;
      }
      case 5:
      case 6: {
        let target;
        if (arg) {
          target = destination(slice(arg, next - 1));
          if (!target) {
            target = refs.get(key(body));
            resume = end + 1;
          }
        } else if (refs.size) {
          const ref = slice(next).match(/^\[([^\[\]]*)\]/);
          target = refs.get(key(ref?.[1] || body));
          if (target && ref) resume += encoder.encode(ref[0]).length;
        }
        if (!target) {
          out.push(slice(i, start));
          resume = start;
          break;
        }
        const label = spans(api, refs, body, depth + 1);
        if (kind === 6)
          out.push(
            '<img src="' +
              target.replace(/"(?= title=|$)/, () => '" alt="' + label.replace(/<[^>]*>/g, "") + '"') +
              " />",
          );
        else out.push('<a href="' + target + ">" + label + "</a>");
        break;
      }
      case 7:
        out.push(escape(body.replace(entities, decodeHTMLStrict)));
        break;
      default:
        throw Error("Unknown span");
    }
    i = resume;
  }
  return out.join("");
}

// A complete single tag may start an HTML block after a blank line.
const completeTag =
  /^(?:<\/[a-z][\w-]*\s*>|<[a-z][\w-]*(?:\s+[a-z_:][\w:.-]*(?:\s*=\s*(?:[^\s"'=<>\x60]+|'[^']*'|"[^"]*"))?)*\s*\/?>)$/i;

function htmlEnd(line, interrupt) {
  const raw = line.match(/^<(script|pre|style|textarea)(?:\s|>|$)/i);
  if (raw) return new RegExp("</" + raw[1] + ">", "i");
  if (line.startsWith("<!--")) return /-->/;
  if (line.startsWith("<?")) return /\?>/;
  if (line.startsWith("<![CDATA[")) return /\]\]>/;
  if (/^<![A-Za-z]/.test(line)) return />/;
  if (
    /^<\/?(?:address|article|aside|base|blockquote|body|caption|center|dd|details|dialog|dir|div|dl|dt|fieldset|figcaption|figure|footer|form|h[1-6]|head|header|hr|html|iframe|li|main|menu|nav|ol|p|section|summary|table|tbody|td|tfoot|th|thead|title|tr|ul)(?:\s|\/?>|$)/i.test(
      line,
    ) ||
    (!interrupt && completeTag.test(line.trim()))
  )
    return "blank";
}

// Defer inline rendering until forward references are known.
function blocks(api, refs, lines, depth = 0, listState = null) {
  if (depth >= limit) return () => tag("p", escape(lines.join("\n")));
  const ops = lines.map((line) => {
    const b = encoder.encode(line);
    const op = api.block(b, b.length);
    // A lone hyphen starts an empty item unless it underlines a paragraph.
    if (op.kind === 4 && op.next === 1 && op.arg === 45) {
      return { ...op, kind: 8, next: op.start, start: line.length, underline: true };
    }
    return op;
  });
  const parts = [];
  let para = [];
  function flush(name = "p") {
    if (!para.length) return;
    const text = para.join("\n").replace(/[ \t]+$/, "");
    para = [];
    const pos = parts.length;
    parts.push(() => {
      const html = spans(api, refs, text);
      return listState && !listState.loose && name === "p"
        ? html + (pos + 1 < parts.length ? "\n" : "")
        : tag(name, html);
    });
  }
  for (let i = 0; i < lines.length; ) {
    const line = lines[i];
    const { kind, start, end, next, arg } = ops[i++];
    const body = line.slice(start);
    if ((kind === 4 || ops[i - 1].underline) && para.length) {
      flush(arg === 61 ? "h1" : "h2");
      continue;
    }
    const stop = kind === 10 && htmlEnd(body, para.length);
    const list = kind === 8 || kind === 9;
    const number = Number(line.slice(0, next));
    if (
      kind === 1 ||
      (kind === 4 && (arg !== 45 || next < 3)) ||
      (kind === 10 && !stop) ||
      (para.length && (kind === 6 || (list && (!body || (kind === 9 && number !== 1)))))
    ) {
      const text = line.replace(/^[ \t]+/, "");
      const ref = !para.length && text.match(/^\[((?:[^\[\]\\]|\\.){1,999})\]:\s*(.*)$/);
      if (ref && !ref[2] && lines[i]?.trim() && destination(lines[i])) ref[2] = lines[i++].trim();
      if (ref && ref[2] && /^\s*["'(]/.test(lines[i]) && destination(ref[2] + " " + lines[i])) {
        ref[2] += " " + lines[i++];
      }
      if (ref && ref[2] && destination(ref[2])) {
        if (!refs.has(key(ref[1]))) refs.set(key(ref[1]), destination(ref[2]));
      } else para.push(text);
      continue;
    }
    flush();
    if (kind === 0) {
      if (listState && parts.length && i < lines.length) listState.loose = true;
      continue;
    }
    if (kind === 2) {
      const text = decoder.decode(encoder.encode(line).subarray(start, end));
      parts.push(() => tag("h" + arg, spans(api, refs, text)));
    } else if (kind === 3 || kind === 4) {
      parts.push(() => "<hr />\n");
    } else if (kind === 5 || kind === 6) {
      const code = [];
      let info = "";
      if (kind === 5) {
        info = unescape(body.trim().split(/\s/)[0]);
        const close = new RegExp("^ {0,3}" + String.fromCharCode(arg) + "{" + (start - next) + ",}[ \\t]*$");
        const indent = new RegExp("^ {0," + next + "}");
        while (i < lines.length) {
          const row = lines[i++];
          if (close.test(row)) break;
          code.push(row.replace(indent, ""));
        }
      } else {
        code.push(body);
        while (ops[i]?.kind === 6 || ops[i]?.kind === 0) {
          code.push(lines[i].slice(ops[i].kind ? ops[i].start : 4));
          i++;
        }
        while (code.at(-1) === "") code.pop();
      }
      const attr = info ? ' class="language-' + escape(info) + '"' : "";
      parts.push(() =>
        tag("pre", "<code" + attr + ">" + escape(code.map((s) => s + "\n").join("")) + "</code>"),
      );
    } else if (kind === 7) {
      const rows = [body];
      while (
        ops[i]?.kind === 7 ||
        ([1, 6].includes(ops[i]?.kind) && rows.at(-1) && !/^(?: {4}| {0,3}(?:`{3}|~{3}))/.test(rows.at(-1)))
      ) {
        rows.push(ops[i].kind === 6 ? lines[i] : lines[i].slice(ops[i].start));
        i++;
      }
      const nested = blocks(api, refs, rows, depth + 1);
      parts.push(() => tag("blockquote", "\n" + nested()));
    } else if (list) {
      const items = [];
      let loose = false;
      do {
        const item = ops[i - 1];
        const rows = [lines[i - 1].slice(item.start)];
        const width = rows[0] ? Math.max(item.next + 2, item.start) : item.next + 2;
        while (i < lines.length) {
          if (!rows[0] && rows.length === 1 && !ops[i].kind) {
            let j = i;
            while (ops[j]?.kind === 0) j++;
            if (ops[j]?.kind !== kind || ops[j].arg !== arg) break;
          }
          if (!ops[i].kind) rows.push("");
          else if (lines[i].startsWith(" ".repeat(width))) rows.push(lines[i].slice(width));
          else if ([1, 6].includes(ops[i].kind) && rows.at(-1)) rows.push(lines[i]);
          else break;
          i++;
        }
        const more = ops[i]?.kind === kind && ops[i].arg === arg;
        while (rows.length && !rows.at(-1)) {
          if (more && rows.length > 1) loose = true;
          if (!more && rows.length > 1 && listState && i < lines.length) listState.loose = true;
          rows.pop();
        }
        if (!rows[0]) rows.shift();
        items.push(rows);
        if (!more) break;
        i++;
      } while (true);
      // Only blank lines at this level loosen the list. Inner blocks
      // consume their own blanks before returning to this loop.
      const state = { loose };
      const render = items.map((rows) => blocks(api, refs, rows, depth + 1, state));
      const name = kind === 8 ? "ul" : "ol";
      const attr = kind === 9 && number !== 1 ? ' start="' + number + '"' : "";
      parts.push(
        () =>
          "<" +
          name +
          attr +
          ">\n" +
          render
            .map((fn) => {
              const item = fn();
              return tag(
                "li",
                (/^<(?:p|pre|h[1-6]|blockquote|ul|ol|hr|div|section|table)\b/.test(item) ? "\n" : "") + item,
              );
            })
            .join("") +
          "</" +
          name +
          ">\n",
      );
    } else if (stop) {
      const raw = [line];
      while (i < lines.length && (stop === "blank" ? ops[i].kind : !stop.test(raw.at(-1))))
        raw.push(lines[i++]);
      parts.push(() => raw.join("\n") + "\n");
    }
  }
  flush();
  return () => parts.map((fn) => fn()).join("");
}

export function renderer(api) {
  return (input) => {
    const text = input.replace(/\r\n?/g, "\n").replaceAll("\0", "\ufffd");
    if (encoder.encode(text).length > 16384) throw RangeError("16 KiB normalized input limit");
    return blocks(api, new Map(), text.replace(/\n$/, "").split("\n"))();
  };
}

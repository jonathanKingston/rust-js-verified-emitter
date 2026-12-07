"""Emit the browser glue for the Rust todo module."""
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    bindings = json.loads((ROOT / "todo-bindings.json").read_text())["browser"]
    source = (ROOT / "browser/todo/adapter.mjs.in").read_text()
    listeners = []
    for binding in bindings:
        target = binding["target"]
        action = binding["action"]
        if target == "form":
            listeners.append(f"""form.addEventListener("submit", event => {{
  event.preventDefault();
  if (send({action}, 0, title.value)) title.value = "";
  title.focus();
}});""")
        elif target == "filters":
            listeners.append(f"""for (const button of filters) {{
  button.addEventListener("click", () => send({action}, Number(button.dataset.filter)));
}}""")
        elif target == "toggle":
            listeners.append(f"""tasks.addEventListener("change", event => {{
  const input = event.target.closest("input[data-id]");
  if (!input) return;
  send({action}, Number(input.dataset.id));
  (document.getElementById(input.id) ?? title).focus();
}});""")
        elif target == "remove":
            listeners.append(f"""tasks.addEventListener("click", event => {{
  const button = event.target.closest("button[data-id]");
  if (!button) return;
  send({action}, Number(button.dataset.id));
  title.focus();
}});""")
        else:
            raise ValueError(f"Unknown todo browser target {target!r}")
    args.output.write_text(
        "// Generated browser adapter for the LLBC-emitted todo module.\n"
        + source.replace("// @listeners@", "\n\n".join(listeners)),
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()

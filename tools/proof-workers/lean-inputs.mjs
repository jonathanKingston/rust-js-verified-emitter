// Deliberately limited lexer for the pinned proof sources, not a Lean parser.
// It locates literal include_str paths while skipping nested comments and
// ordinary/escaped/raw strings, character literals and quoted identifiers.
export function scanLean(text){
 const tokens=[],comments=[],mask=text.split('');let i=0;
 const blank=(a,b)=>{for(let k=a;k<b;k++)if(mask[k]!=='\n'&&mask[k]!=='\r')mask[k]=' ';};
 while(i<text.length){
  if(/\s/.test(text[i])){i++;continue;}
  if(text.startsWith('--',i)){const start=i;while(i<text.length&&text[i]!=='\n')i++;comments.push({start,end:i});blank(start,i);continue;}
  if(text.startsWith('/-',i)){const start=i;i+=2;let depth=1;while(i<text.length&&depth){if(text.startsWith('/-',i)){depth++;i+=2;}else if(text.startsWith('-/',i)){depth--;i+=2;}else i++;}if(depth)throw Error('Unterminated Lean block comment');comments.push({start,end:i});blank(start,i);continue;}
  const raw=text.slice(i).match(/^r(#+)?"/);
  if(raw){const start=i,hashes=raw[1]??'',contentStart=i+raw[0].length,close='"'+hashes,end=text.indexOf(close,contentStart);if(end<0)throw Error('Unterminated Lean raw string');i=end+close.length;tokens.push({kind:'string',start,end:i,contentStart,contentEnd:end,raw:true,value:text.slice(contentStart,end)});blank(start,i);continue;}
  if(text[i]==='"'){const start=i++;while(i<text.length){if(text[i]==='\\'){i+=2;continue;}if(text[i++]==='"')break;}if(text[i-1]!=='"')throw Error('Unterminated Lean string');tokens.push({kind:'string',start,end:i,contentStart:start+1,contentEnd:i-1,raw:false,literal:text.slice(start,i)});blank(start,i);continue;}
  if(text[i]==='«'){const start=i++;while(i<text.length&&text[i]!=='»')i++;if(i===text.length)throw Error('Unterminated quoted identifier');i++;tokens.push({kind:'quoted',start,end:i});blank(start,i);continue;}
  if(text[i]==="'"){const start=i++;while(i<text.length){if(text[i]==='\\'){i+=2;continue;}if(text[i++]==="'")break;}tokens.push({kind:'character',start,end:i});blank(start,i);continue;}
  const word=text.slice(i).match(/^[\p{L}_][\p{L}\p{N}_'.]*/u);
  if(word){tokens.push({kind:'word',value:word[0],start:i,end:i+word[0].length});i+=word[0].length;continue;}
  tokens.push({kind:'punctuation',value:text[i],start:i,end:i+1});i++;
 }
 return{tokens,comments,code:mask.join('')};
}
export function literalIncludes(text){
 const scan=scanLean(text),includes=[];
 for(let i=0;i<scan.tokens.length;i++)if(scan.tokens[i].kind==='word'&&scan.tokens[i].value==='include_str'){
  const token=scan.tokens[i+1];if(!token||token.kind!=='string')throw Error('Actual include_str path is not a supported literal');
  let value;try{value=token.raw?token.value:JSON.parse(token.literal);}catch{throw Error('Actual include_str path literal cannot be decoded');}
  if(typeof value!=='string')throw Error('Invalid include_str path');includes.push({...token,value});
 }
 return includes;
}
export function imports(text){
 const code=scanLean(text).code,names=[];
 for(const match of code.matchAll(/^(?:(?:public|private|meta) )*import (?:all )?([^\n]+)/gm)){
  const parts=match[1].trim().split(/\s+/);if(!parts.length||parts.some(n=>!n||!/^[A-Za-z_][A-Za-z_0-9.]*$/.test(n)))throw Error('Unsupported actual import syntax');names.push(...parts);
 }
 return names;
}

// Directory paths only; never rewrite arbitrary program/source text.
export function canonical(path,prefixes){
 const text=String(path),flag=text.match(/^(--root=)(.*)$/);
 if(flag)return flag[1]+canonical(flag[2],prefixes);
 for(const[from,to]of [...prefixes].sort((a,b)=>b[0].length-a[0].length))if(text===from||text.startsWith(from+'/'))return to+text.slice(from.length);
 return text;
}

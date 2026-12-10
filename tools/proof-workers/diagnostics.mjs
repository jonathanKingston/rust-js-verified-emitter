// Per-stream complete line parsing plus sticky full-chunk fatal evidence.
import{StringDecoder}from'node:string_decoder';
import{resourceDiagnostic,infrastructureDiagnostic,fatalToolDiagnostic}from'./diagnostic-patterns.mjs';
import{classifyAdmissionLine,classifyFailure}from'./runtime-outcomes.mjs';
export function diagnosticTracker(record){
 const streams=new Map();let finished=false;
 const tracker={tail:'',checkingError:false,resource:false,infrastructure:false,fatalTool:false,unexpectedUncaught:false,uncaughtCount:0,runtimeLineCount:0,admissionCategories:new Set(),admissionLines:[],
  line(line){if(line.endsWith('\r'))line=line.slice(0,-1);if(!line.length)return;
   if(record?.identity?.role==='runtime')this.runtimeLineCount++;
   const count=[...line.matchAll(/uncaught exception:/gi)].length,category=classifyAdmissionLine(record??{},line);
   if(count){this.uncaughtCount+=count;if(count!==1||this.uncaughtCount>1||!category){this.unexpectedUncaught=true;this.fatalTool=true;}}
   if(category){this.admissionCategories.add(category);this.admissionLines.push(line);}
  },
  text(text,state){const observed=state.tail+text;
   this.checkingError||=/error:/.test(observed);this.resource||=resourceDiagnostic.test(observed);this.infrastructure||=infrastructureDiagnostic.test(observed);this.fatalTool||=fatalToolDiagnostic.test(observed);
   state.tail=observed.slice(-32768);this.tail=state.tail;
   state.line+=text;const lines=state.line.split('\n');state.line=lines.pop();for(const line of lines)this.line(line);
  },
  observe(chunk,stream='stdout'){if(finished)throw Error('Diagnostic stream already finished');if(!['stdout','stderr'].includes(stream))throw Error('Unknown diagnostic stream');
   let state=streams.get(stream);if(!state){state={tail:'',line:'',decoder:new StringDecoder('utf8')};streams.set(stream,state);}this.text(state.decoder.write(Buffer.isBuffer(chunk)?chunk:Buffer.from(String(chunk))),state);
  },
  finish(){if(finished)return;for(const state of streams.values()){this.text(state.decoder.end(),state);if(state.line.length)this.line(state.line);state.line='';}finished=true;},
  classify(finalRecord=record){this.finish();if(this.resource||this.infrastructure||this.fatalTool)return null;
   if(finalRecord?.identity?.role==='runtime'&&finalRecord.status!==0&&(this.runtimeLineCount!==1||this.admissionLines.length!==1))return null;
   return classifyFailure(finalRecord,this.admissionLines.join('\n'),this.checkingError);
  }};return tracker;
}

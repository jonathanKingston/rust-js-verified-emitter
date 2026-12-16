import assert from 'node:assert/strict';
import test from 'node:test';
import {bindTabAudio} from './tab-audio-browser.mjs';

const flush=()=>new Promise(resolve=>setImmediate(resolve));

function fixture({surface='browser',hasAudio=true,error,defer=false,deferResume=false}={}) {
 const track=()=>Object.assign(new EventTarget(),{
  readyState:'live',stop(){this.readyState='ended';},
 });
 const video=Object.assign(track(),{getSettings:()=>({displaySurface:surface})});
 const audio=track(), tracks=hasAudio?[video,audio]:[video];
 const stream={getTracks:()=>tracks,getVideoTracks:()=>[video],getAudioTracks:()=>hasAudio?[audio]:[]};
 const states=[];
 let finish,resume,rejectResume,options,connections=0,closes=0;
 const analyser={disconnect(){}};
 const node={connect(target){assert.equal(target,analyser);connections++;},disconnect(){}};
 const capture=bindTabAudio({
  mediaDevices:{async getDisplayMedia(opts){
   options=opts;
   if(error)throw error;
   if(defer)await new Promise(resolve=>{finish=resolve;});
   return stream;
  }},
  createContext:()=>({createMediaStreamSource:s=>{assert.equal(s,stream);return node;},
   createAnalyser:()=>analyser,async resume(){if(deferResume)await new Promise((resolve,reject)=>{resume=resolve;rejectResume=reject;});},
   async close(){closes++;}}),
  onView:s=>states.push(s),
 });
 return {capture,audio,video,analyser,states,options:()=>options,connections:()=>connections,
  closes:()=>closes,finish:()=>finish(),resume:()=>resume(),rejectResume:()=>rejectResume(new Error('Closed'))};
}

test('emitted controller only connects the shared audio to an analyser',async()=>{
 const f=fixture();f.capture.toggle();await flush();
 assert.equal(f.options().video.displaySurface,'browser');
 assert.equal(f.options().selfBrowserSurface,'exclude');
 assert.equal(f.options().systemAudio,'exclude');
 assert.equal(f.video.readyState,'ended');
 assert.equal(f.audio.readyState,'live');
 assert.equal(f.connections(),1);
 assert.equal(f.states.at(-1).analyser,f.analyser);
 f.capture.toggle();
 assert.equal(f.audio.readyState,'ended');
 assert.equal(f.closes(),1);assert.equal(f.states.at(-1).analyser,null);
});

test('rejects windows, screens and tabs without audio before creating a graph',async()=>{
 for(const input of [{surface:'window'},{surface:'monitor'},{hasAudio:false}]){
  const f=fixture(input);f.capture.toggle();await flush();
  assert.match(f.states.at(-1).message,input.hasAudio===false?/No tab audio was shared/:/not a window/);
  assert.equal(f.states.at(-1).analyser,null);
  assert.equal(f.video.readyState,'ended');assert.equal(f.connections(),0);
  if(input.hasAudio!==false)assert.equal(f.audio.readyState,'ended');
 }
});

test('native stop, chooser cancellation, and a late result are safe',async()=>{
 const f=fixture();f.capture.toggle();await flush();
 f.audio.dispatchEvent(new Event('ended'));
 assert.equal(f.states.at(-1).analyser,null);assert.equal(f.closes(),1);
 const denied=fixture({error:new DOMException('Dismissed','NotAllowedError')});
 denied.capture.toggle();await flush();assert.equal(denied.states.at(-1).message,'No tab shared.');
 const late=fixture({defer:true});
 late.capture.toggle();late.capture.toggle(); // Duplicate click must not open a new picker.
 assert.equal(late.states.length,2);
 late.capture.cancel();
 late.finish();await flush();
 assert.equal(late.audio.readyState,'ended');assert.equal(late.connections(),0);
 assert.equal(late.states.at(-1).message,'Tab sharing stopped.');
});

test('sharing can be stopped while the audio context starts',async()=>{
 for(const complete of ['resume','rejectResume']){
  const f=fixture({deferResume:true});f.capture.toggle();await flush();
  assert.equal(f.states.at(-1).disabled,false);
  assert.equal(f.states.at(-1).label,'Stop sharing');
  assert.equal(f.states.at(-1).analyser,null);
  assert.equal(f.audio.readyState,'live');
  assert.equal(f.video.readyState,'ended');
  f.capture.toggle();
  const stopState=f.states.at(-1);
  assert.equal(stopState.label,'Share tab audio');
  assert.equal(f.audio.readyState,'ended');
  const next=fixture();next.capture.toggle();await flush();
  f[complete]();await flush();
  assert.equal(f.states.at(-1),stopState);
  assert.equal(f.closes(),1);
  assert.equal(next.states.at(-1).analyser,next.analyser);
  next.capture.cancel();
 }
});

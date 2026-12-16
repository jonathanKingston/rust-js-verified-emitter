import assert from 'node:assert/strict';
import test from 'node:test';
import {createTabAudio} from './tab-audio.mjs';

function fixture({surface='browser',hasAudio=true,error,defer=false}={}) {
 const track=()=>Object.assign(new EventTarget(),{
  readyState:'live',stop(){this.readyState='ended';},
 });
 const video=Object.assign(track(),{getSettings:()=>({displaySurface:surface})});
 const audio=track(), tracks=hasAudio?[video,audio]:[video];
 const stream={getTracks:()=>tracks,getVideoTracks:()=>[video],getAudioTracks:()=>hasAudio?[audio]:[]};
 const states=[];
 let finish, options, connections=0, closes=0;
 const node={connect(){connections++;},disconnect(){}}, analyser={disconnect(){}};
 const capture=createTabAudio({
  mediaDevices:{async getDisplayMedia(opts){
   options=opts;
   if(error)throw error;
   if(defer)await new Promise(resolve=>{finish=resolve;});
   return stream;
  }},
  createContext:()=>({createMediaStreamSource:s=>{assert.equal(s,stream);return node;},
   createAnalyser:()=>analyser,async resume(){},async close(){closes++;}}),
  onState:s=>states.push(s),
 });
 return {capture, audio, video, analyser, states, options:()=>options, connections:()=>connections, closes:()=>closes, finish:()=>finish()};
}

test('only connects a tab audio source to an analyser and stops it on request',async()=>{
 const f=fixture();await f.capture.start();
 assert.equal(f.options().video.displaySurface,'browser');
 assert.equal(f.options().selfBrowserSurface,'exclude');
 assert.equal(f.options().systemAudio,'exclude');
 assert.equal(f.video.readyState,'ended');
 assert.equal(f.audio.readyState,'live');
 assert.equal(f.connections(),1);
 assert.equal(f.states.at(-1).analyser,f.analyser);
 f.capture.stop();assert.equal(f.audio.readyState,'ended');
 assert.equal(f.closes(),1);assert.equal(f.states.at(-1).analyser,null);
});
test('rejects window/screen streams and tabs without audio',async()=>{
 for(const input of [{surface:'window'},{surface:'monitor'},{hasAudio:false}]){
  const f=fixture(input);await f.capture.start();assert.equal(f.states.at(-1).analyser,null);
  assert.equal(f.video.readyState,'ended');assert.equal(f.connections(),0);
  if(input.hasAudio!==false)assert.equal(f.audio.readyState,'ended');
 }
});
test('native stop, permission cancellation, and a late chooser result are safe',async()=>{
 const f=fixture();await f.capture.start();
 f.audio.dispatchEvent(new Event('ended'));
 assert.equal(f.states.at(-1).analyser,null);assert.equal(f.closes(),1);
 const denied=fixture({error:new DOMException('Dismissed','NotAllowedError')});
 await denied.capture.start();assert.equal(denied.states.at(-1).message,'No tab shared.');
 const late=fixture({defer:true}), starting=late.capture.start();
 late.capture.stop();late.finish();await starting;
 assert.equal(late.audio.readyState,'ended');assert.equal(late.connections(),0);
});

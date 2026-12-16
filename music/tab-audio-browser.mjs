// Web-platform bindings for the Rust controller. This module owns only the
// browser handles, promise/event adapters, and the page's render callback.
import {mount,toggle,cancel,picked,resumed,ended,failed} from './tab-audio-core.mjs';

let browser, state=0;
const captures=new Map();

export function bindTabAudio(bindings) {
 browser=bindings;
 mount();
 return {toggle,cancel};
}
export const load_state=()=>state;
export const store_state=value=>{state=value;};
export const can_share=()=>typeof browser.mediaDevices?.getDisplayMedia==='function' &&
 typeof browser.createContext==='function';
export const set_view=(label,message,disabled,live)=>browser.onView({
 label,message,disabled,analyser:live?captures.get((state & 0xffff_fffc) >>> 0)?.analyser:null,
});

export async function choose_tab(session) {
 try {
  const stream=await browser.mediaDevices.getDisplayMedia({
   video:{displaySurface:'browser'},audio:{suppressLocalAudioPlayback:false},
   selfBrowserSurface:'exclude',systemAudio:'exclude',windowAudio:'exclude',monitorTypeSurfaces:'exclude',
  });
  const entry={stream};
  captures.set(session,entry);
  const video=stream.getVideoTracks();
  const tab=video.length===1 && video[0].getSettings().displaySurface==='browser';
  video.forEach(track=>track.stop()); // Required by the picker; never consumed.
  const audio=stream.getAudioTracks();
  if(audio.length===1)entry.track=audio[0];
  picked(session,tab,entry.track?.readyState==='live');
 } catch(error) {
  discard_capture(session);
  failed(session,error?.name==='NotAllowedError'||error?.name==='AbortError');
 }
}

export function discard_capture(session) {
 const entry=captures.get(session);
 if(!entry)return;
 captures.delete(session);
 const {stream,track,listener,context,source,analyser}=entry;
 if(listener)track.removeEventListener('ended',listener);
 stream.getTracks().forEach(item=>item.stop());
 source?.disconnect();
 analyser?.disconnect();
 if(context && context.state!=='closed')void context.close().catch(()=>{});
}

export async function start_analyser(session) {
 const entry=captures.get(session);
 try {
  entry.listener=()=>ended(session);
  entry.track.addEventListener('ended',entry.listener,{once:true});
  entry.context=browser.createContext();
  entry.source=entry.context.createMediaStreamSource(entry.stream);
  entry.analyser=entry.context.createAnalyser();
  entry.analyser.fftSize=1024;
  entry.analyser.smoothingTimeConstant=.62;
  entry.source.connect(entry.analyser); // No connection to playback or export.
  await entry.context.resume();
  resumed(session,entry.track.readyState==='live');
 } catch {
  failed(session,false);
 }
}

import { start, dom_query, dom_listen } from "/dist/dom-checked.mjs";
import { checkDomListenerLifetime } from "/tools/dom_listener_lifetime_checks.mjs";
import { checkLegacyAppAbi } from "./assertions.mjs";

const result = document.querySelector("#result");
const evidence = document.querySelector("#evidence");

try {
  const backend = new URL(location.href).searchParams.get("backend");
  if (backend !== "shared" && backend !== "legacy") {
    throw new Error("Expected the shared or legacy backend");
  }
  const app = await import(backend === "shared" ? "/dist/todo-dom.mjs" : "/dist/todo-dom-legacy.mjs");
  if (Object.keys(app).sort().join(",") !== "mount,on_event,unmount") {
    throw new Error("Unexpected original TodoMVC exports");
  }
  const observations = await checkLegacyAppAbi({
    ...app, start, dom_query, dom_listen, checkDomListenerLifetime,
  });
  evidence.textContent = JSON.stringify(observations, null, 2);
  result.textContent = "APP ABI PASS";
} catch (error) {
  evidence.textContent = JSON.stringify({ failure: { name: error.name, message: error.message, stack: error.stack } }, null, 2);
  result.textContent = error.stack;
}

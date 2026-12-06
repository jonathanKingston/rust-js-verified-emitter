import { update_mut } from "../dist/counter.mjs";
import { render } from "../dist/host.mjs";

let count = 0;
render(count);

for (const [id, increment] of [["increment", true], ["decrement", false]]) {
  document.getElementById(id).addEventListener("click", () => {
    count = update_mut(count, increment);
    render(count);
  });
}

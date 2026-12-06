import { format } from "d3-format";

const decimal = format("d");

export function formatCount(count) {
  return decimal(count);
}

export function setElementText(id, text) {
  const element = document.getElementById(id);
  if (!element) throw new Error(`Missing element #${id}`);
  element.textContent = text;
}

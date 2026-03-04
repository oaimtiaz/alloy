// Alloy Language Extension — LSP client
// Starts the Alloy language server (`alloy --lsp`) and connects it to VS Code.

const { LanguageClient, TransportKind } = require("vscode-languageclient/node");
const vscode = require("vscode");

let client;

function activate(context) {
  const config = vscode.workspace.getConfiguration("alloy");
  const serverPath = config.get("serverPath", "alloy");

  const serverOptions = {
    command: serverPath,
    args: ["--lsp"],
    transport: TransportKind.stdio,
  };

  const clientOptions = {
    documentSelector: [{ scheme: "file", language: "alloy" }],
  };

  client = new LanguageClient(
    "alloy",
    "Alloy Language Server",
    serverOptions,
    clientOptions
  );

  client.start();
}

function deactivate() {
  if (client) {
    return client.stop();
  }
}

module.exports = { activate, deactivate };

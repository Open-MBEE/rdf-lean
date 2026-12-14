// The few Node.js APIs the client uses, declared here so that TypeScript is the only
// development dependency (no @types/node). Not part of the published types.

declare module "node:child_process" {
  interface ExecFileOptions {
    cwd?: string;
    timeout?: number;
    maxBuffer?: number;
    encoding?: "utf8";
    env?: Record<string, string | undefined>;
  }
  interface ExecFileError extends Error {
    code?: number | string | null;
  }
  export function execFile(
    file: string,
    args: readonly string[],
    options: ExecFileOptions,
    callback: (error: ExecFileError | null, stdout: string, stderr: string) => void,
  ): unknown;
}

declare module "node:fs" {
  export const constants: { X_OK: number };
  export function accessSync(path: string, mode?: number): void;
  export function statSync(path: string): { isFile(): boolean };
}

declare module "node:path" {
  export const delimiter: string;
  export function join(...parts: string[]): string;
  export function resolve(...parts: string[]): string;
}

declare const process: { env: Record<string, string | undefined> };

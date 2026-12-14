# LeanRDF's checkers in a container: no Lean toolchain in the image.
#
#   docker build -t leanrdf .
#   docker run --rm -v "$PWD:/work" leanrdf leanrdf-check --data d.nt --query q.nt --cert c.json --json
#   docker run --rm -i -v "$PWD:/work" leanrdf leanrdf-mcp      # an MCP server on stdio
#
# Stage 1 installs elan and the pinned toolchain (lean-toolchain) and runs scripts/dist.sh, the
# same script that builds the release tarballs. Stage 2 is a slim Debian with only the staged
# executables, the licences and the README, run as a non-root user. There is no ENTRYPOINT:
# the command names the executable, as on a host where the tarball's bin/ is on PATH.

FROM debian:bookworm-slim AS build
RUN apt-get update \
 && apt-get install -y --no-install-recommends binutils ca-certificates curl git \
 && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain none
WORKDIR /src
COPY . .
# The toolchain named by lean-toolchain is installed on first use.
RUN scripts/dist.sh --out /dist \
 && mkdir /stage \
 && tar -xzf /dist/leanrdf-*.tar.gz -C /stage --strip-components=1

FROM debian:bookworm-slim
LABEL org.opencontainers.image.source="https://github.com/Volland/rdf-lean" \
      org.opencontainers.image.description="LeanRDF's proven checkers and MCP server, with no Lean toolchain" \
      org.opencontainers.image.licenses="MIT OR Apache-2.0"
COPY --from=build /stage /opt/leanrdf
RUN useradd --create-home --uid 10001 leanrdf && mkdir /work && chown leanrdf /work
ENV PATH=/opt/leanrdf/bin:$PATH
USER leanrdf
WORKDIR /work
CMD ["leanrdf-check", "--help"]

# NoCompiler Tutorials

| Tutorial | English | 日本語 |
| --- | --- | --- |
| 1. GStreamer: chroma upsampling | [English](gstreamer.md) | [日本語](gstreamer.ja.md) |
| 2. OctoMap: combining automatic and handwritten proofs | [English](octomap.md) | [日本語](octomap.ja.md) |
| 3. statrs: approximation with a guaranteed error bound | [English](statrs.md) | [日本語](statrs.ja.md) |

## NoCompiler Cloud

[日本語のセットアップ手順](#cloud-ja)

You can run the GStreamer proof and the first OctoMap check on NoCompiler Cloud without installing Lean locally. To complete OctoMap, install the local CLI too. [statrs](statrs.md) requires support for 17 input bounds.

[Request a beta invitation](https://github.com/nocompiler-dev/NoCompiler-Cloud#nocompiler-cloud). With Python 3.10 or newer, run the following in Bash and enter your invitation token at the prompt. Keep the token out of agent prompts and version control.

```bash
python3 -m pip install nocompiler-cloud
read -rs -p 'API token: ' NOCOMPILER_API_TOKEN && export NOCOMPILER_API_TOKEN
echo
```

Return to [GStreamer](gstreamer.md) or [OctoMap](octomap.md) in the same shell. The Cloud commands upload the two assembly files and certificate, print the JSON report and save available artifacts to a new `--keep` path. Choose a fresh path for each run. The first job can take several minutes. Check the report's `status`, theorem and assumptions. See the [Cloud API guide](https://github.com/nocompiler-dev/NoCompiler-Cloud/blob/main/docs/api.md) for job management and limits.

<a id="cloud-ja"></a>

## NoCompiler Cloud のセットアップ

GStreamer の証明と OctoMap の最初の自動検査は、手元に Lean をインストールせずに実行できます。OctoMap の最後の証明にはローカル版も必要です。[statrs](statrs.ja.md) には入力範囲を 17 個指定できる環境が必要です。

[ベータ版の招待を申し込み](https://github.com/nocompiler-dev/NoCompiler-Cloud/blob/main/README.ja.md)、Python 3.10 以上の環境で以下を Bash から実行します。入力を求められたら招待トークンを貼り付けてください。トークンは AI への指示文や Git に含めないでください。

```bash
python3 -m pip install nocompiler-cloud
read -rs -p 'API token: ' NOCOMPILER_API_TOKEN && export NOCOMPILER_API_TOKEN
echo
```

同じターミナルで [GStreamer](gstreamer.ja.md) または [OctoMap](octomap.ja.md) に戻ります。Cloud 版のコマンドはアセンブリ 2 ファイルと certificate をアップロードし、JSON レポートを表示します。取得できた成果物は `--keep` の指定先に保存されるので、実行ごとに新しい名前を指定してください。初回は数分かかることがあります。レポートで `status`、定理、仮定を確認しましょう。ジョブの管理方法や制限は [Cloud API ガイド](https://github.com/nocompiler-dev/NoCompiler-Cloud/blob/main/docs/api.md)を参照してください。

@echo off
chcp 65001 >nul
set PYTHONIOENCODING=utf-8
cd /d "%~dp0"

echo ======================================================================
echo  [AimLog] Shorts Auto Generator and YouTube Uploader
echo ======================================================================
echo.

echo [1/4] Pulling latest articles from GitHub (conflict-safe)...
python make_short.py --git-sync-pull
if errorlevel 1 (
    echo [WARN] Failed to pull latest changes. Continuing with current local data...
)
echo.

echo [2/4] Syncing published status from Google Sheets...
python pipeline.py --sync-only
echo.

echo [3/4] Generating Shorts and uploading to YouTube...
python make_short.py %*
echo.

echo [4/4] Saving history to GitHub (with auto-merge and retry)...
python make_short.py --git-sync-push --mode shorts
if errorlevel 1 (
    echo.
    echo ======================================================================
    echo  [WARN] Git push failed after retries! Check the error message above.
    echo ======================================================================
    pause
    exit /b 1
)

echo.
echo ======================================================================
echo  All tasks finished! Press any key to close this window.
echo ======================================================================
pause

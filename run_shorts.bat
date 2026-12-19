@echo off
chcp 65001 >nul
set PYTHONIOENCODING=utf-8
cd /d "%~dp0"

echo ======================================================================
echo  [AimLog] Shorts Auto Generator and YouTube Uploader
echo ======================================================================
echo.

python make_short.py --run-batch-locked %*
set EXIT_CODE=%errorlevel%

echo.
if "%EXIT_CODE%"=="2" (
    echo ======================================================================
    echo  [INFO] Already running in another window. Closing duplicate run.
    echo ======================================================================
    pause
    exit /b 2
)
if not "%EXIT_CODE%"=="0" (
    echo ======================================================================
    echo  [WARN] Finished with errors (code %EXIT_CODE%). Check messages above.
    echo ======================================================================
    pause
    exit /b %EXIT_CODE%
)

echo ======================================================================
echo  All tasks finished! Press any key to close this window.
echo ======================================================================
pause

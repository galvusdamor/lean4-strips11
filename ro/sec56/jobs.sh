#!/bin/bash
# args: n c seed
n=$1;c=$2;s=$3
it=8000000; [ $n -ge 8 ] && it=15000000
./an $n $c $((4*n)) $it $s 1.5 > out/rand_n${n}_c${c}_s${s}.txt

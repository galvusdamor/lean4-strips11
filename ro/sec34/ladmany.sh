#!/bin/bash
# several ladder instances per depth; record start and final lengths
K=$1; for s in $(seq $2 $3); do timeout 900 python3 ladder.py $K $s 2000 > lm_${K}_$s.txt 2>&1; echo "K=$K seed=$s $(head -n1 lm_${K}_$s.txt | awk '{print $NF}') -> $(grep 'final length' lm_${K}_$s.txt | awk '{print $NF}')" >> ladmany_$K.txt; done

NVCC ?= $(shell command -v nvcc 2>/dev/null || echo /usr/local/cuda/bin/nvcc)
CXX ?= g++
CUDA_ARCH ?= sm_90
# Note: NO --use_fast_math so IEEE-754 half2 integer arithmetic stays 100% bit-exact!
NVCC_FLAGS := -O3 -std=c++17 -arch=$(CUDA_ARCH) -Xcompiler -pthread -lineinfo
CXX_FLAGS := -O3 -std=c++17 -pthread

all: gilbreath_gpu

gilbreath_gpu: src/main.cu src/common.h src/cpu_ref.h src/gpu_sieve.cuh src/gpu_phase2.cuh
	$(NVCC) $(NVCC_FLAGS) src/main.cu -o gilbreath_gpu

spot_check: src/spot_check.cpp src/cpu_ref.h
	$(CXX) $(CXX_FLAGS) src/spot_check.cpp -o spot_check

clean:
	rm -f gilbreath_gpu spot_check

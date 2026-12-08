import sys
def twogoal(n):
    A=[]
    for i in range(n-1): A.append((i,1,i+1,1))
    for i in range(1,n-1): A.append((i,0,i-1,0))
    A.append((0,0,0,1)); A.append((n-2,1,n-2,0))
    for j in range(1,n): 
        if n-j!=j: A.append((n-j,1,j,1))
        if j-1!=n-2-j and 0<=n-2-j<n: A.append((j-1,0,n-2-j,0))
    A=[a for a in A if 0<=a[2]<n]
    return A,[(n//2-1,0),(n//2,1)]
if __name__=="__main__":
    n=int(sys.argv[1]);A,G=twogoal(n)
    for a in A: print("a",*a)
    for g in G: print("g",*g)

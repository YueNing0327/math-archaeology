import JointEntropy.PentCreditTree

namespace JointEntropy.PentCredit
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def root0 : Box := ⟨pt 100000000,pt 10000000000,pt 0,pt 8000000000000,false,false⟩
def root1 : Box := ⟨pt 10000000000,pt 100000000000,pt 0,pt 8000000000000,false,false⟩
def root2 : Box := ⟨pt 100000000000,pt 530000000000,pt 0,pt 8000000000000,false,false⟩
def root3 : Box := ⟨pt 530000000000,pt 1000000000000,pt 0,pt 8000000000000,true,false⟩
def root4 : Box := ⟨pt 1000000000000,pt 1000000000000,pt 0,pt 8000000000000,true,true⟩
end JointEntropy.PentCredit

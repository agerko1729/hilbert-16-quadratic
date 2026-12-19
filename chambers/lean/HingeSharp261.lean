import HingeShield261
import MarinaJudgment261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {c:ℝ}
open FourCycles Confinement One.Stable Ascend
open Tests (Ceiling)
open Rock.Marina (Sharp)
theorem robust (hn:2≤(sizes f m).2):Tests.Robust f m:=by
  intro G _ _ h
  have ht:(field f).nest m⊆{G}:=fun H hH=>mem_singleton_iff.mpr (h H hH.1.1 hH.2.2).symm
  have hu: (2:ℕ∞)≤1:=hn.trans ((encard_mono ht).trans_eq (encard_singleton _))
  norm_num at hu
theorem sharp_live (hp:Sharp p.q p.B p.C) (he:vel p.make m=0)
    (hs:Safe p.make m) (hn:Enough p.make m):p.make∈U:=by
  have hc:=hn.me he
  apply hs.reg _ hc
  intro hi
  have ht:=hs.2.1
  have hm:=hs.2.2.1.height
  obtain ⟨z,hz⟩:=hs.2.2.2
  have hC:Rock.Marina.Claim p.make m:=⟨(disk_marks _).subset_good (mark hc),ht.ne',hi,robust hc⟩
  obtain ⟨w,hv,hb,_⟩:=hC.judge hm ht hp
  have h:=Ascend.push_model w
  have hy:0<(act (Ascend.matrix w) m+0).2:=by rw [Ascend.mat];exact Tests.Roots.mot w hm
  have hd:0<determinant (Ascend.matrix w)*w.change.scale:=Corners.sign_frame w.hs w.change.nz rfl
  apply rejects hb (zero_push h (zero_smul he _)) hy _ ((hn.scaled w.change.nz).push h)
    (zero_push h (zero_smul hz.1 _)) _ _ (hz.2.2.2.twist h hd)
  · rw [(h.eigenvalues m).1,smul_tr];exact mul_neg_of_neg_of_pos hv ht
  · rw [(h.eigenvalues z).2,smul_det];exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero w.change.nz) hz.2.1
  rw [(h.eigenvalues z).1,smul_tr];exact mul_neg_of_neg_of_pos hv hz.2.2.1
def Patch (f:Coeff):=∃m,vel f m=0 ∧ Safe f m ∧ Enough f m
theorem Patch.push (hf:Patch f) (h:Pushes M u f g) (hd:0<determinant M):Patch g:=by
  obtain ⟨m,he,hs,hn⟩:=hf
  exact ⟨_,zero_push h he,hs.push h hd,hn.push h⟩
theorem Patch.near (hf:Patch f):∀ᶠg in 𝓝 f,Patch g:=by
  obtain ⟨m,he,hs,hn⟩:=hf
  have hk:0<Chambers.det f m:=(good_det ((disk_marks _).subset_good (mark (hn.me he)))).trans_eq (field_det ..)
  obtain ⟨a,ha⟩:=Zeros.branch_exists he hk.ne'
  have hv:Tendsto (fun g:Coeff=>(g,a g)) (𝓝 f) (𝓝 (f,m)):=by
    rw [←ha.start];exact continuousAt_id.prodMk ha.continuous
  filter_upwards [ha.solves,hv.eventually hs.near,hv.eventually hn.near] with g he hs hn
  exact ⟨_,he,hs,hn⟩
theorem Patch.sharp (hf:Patch p.make) (hp:Sharp p.q p.B p.C):p.make∈U:=by
  obtain ⟨m,he,hs,hn⟩:=hf
  exact sharp_live hp he hs hn

end Chambers.Hinge

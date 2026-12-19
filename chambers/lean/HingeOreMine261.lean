import HingeOreFirst261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e q i j:ℝ} {u v:ℝ×ℝ}

def c (e A W i j:ℝ):=(1-W)*A^2+W*(e*j*A-W*i)
def l (e A W i j:ℝ):= -(j+e*T A W*i)
def n (e A i j:ℝ):=1+A-e*j-i
def band (e A W:ℝ):Set (ℝ×ℝ):={v|0<v.1 ∧ 0<v.2 ∧ 0<c e A W v.1 v.2 ∧ 0<l e A W v.1 v.2 ∧ 0<n e A v.1 v.2}
abbrev Tile:=(ℝ×ℝ)×(ℝ×ℝ)
def mine (e:ℝ):Set Tile:={z|0<z.1.1 ∧ 0<z.1.2 ∧ z.2∈band e z.1.1 z.1.2}
def ore (e:ℝ) (z:Tile):Coeff:=F z.1.1 (e*z.1.2*Real.sqrt z.2.1) (z.2.2/Real.sqrt z.2.1) z.1.2
theorem equations (he:e^2=1) (hb:B=e*W*N):
    C A B D W=c e A W (N^2) (D*N) ∧ E A B D W=W^2*n e A (N^2) (D*N) ∧
      first A B D W*N= -W*l e A W (N^2) (D*N):=by
  rw [hb]
  unfold C c E n first l
  refine ⟨?_,?_,by ring⟩ <;>linear_combination -(W*N)^2*he
theorem physical (he:e^2=1) {z:Tile} (h:z∈mine e):Weak (ore e z):=by
  obtain ⟨⟨A,W⟩,i,j⟩:=z
  change 0<A ∧ 0<W ∧ 0 < i ∧ 0 < j ∧ 0<c e A W i j ∧ 0<l e A W i j ∧ 0<n e A i j at h
  obtain ⟨ha,hw,hi,hj,hc,hl,ht⟩:=h
  have hp:=Real.sqrt_pos.mpr hi
  obtain ⟨hq,hr,hs⟩:=equations (A:=A) (W:=W) (D:=j/Real.sqrt i) (N:=Real.sqrt i) he rfl
  simp only [Real.sq_sqrt hi.le,div_mul_cancel₀ _ hp.ne'] at hq hr hs
  apply Open.dark ⟨ha,hq.symm ▸ hc,div_pos hj hp,hw,hr.symm ▸ mul_pos (sq_pos_of_pos hw) ht⟩
  exact neg_of_mul_neg_left (hs.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hw) hl)) hp.le
theorem decode (he:e^2=1) (h:Open A B D W) (hb:0<e*B) (hf:first A B D W<0):
    F A B D W∈ore e '' mine e:=by
  let N:=e*B/W
  have hp:0<N:=div_pos hb h.wide
  have hx:B=e*W*N:=by
    rw [mul_assoc,show W*N=e*B from mul_div_cancel₀ _ h.wide.ne',←mul_assoc,←pow_two,he,one_mul]
  obtain ⟨hq,hr,hs⟩:=equations (A:=A) (D:=D) he hx
  have hn:0<n e A (N^2) (D*N):=pos_of_mul_pos_right (hr ▸ h.edge) (sq_nonneg W)
  have hl:0<l e A W (N^2) (D*N):=pos_of_mul_neg_right (hs ▸ mul_neg_of_neg_of_pos hf hp) (neg_nonpos.mpr h.wide.le)
  refine ⟨((A,W),N^2,D*N),⟨h.pos,h.wide,sq_pos_of_pos hp,mul_pos h.warm hp,hq ▸ h.cut,hl,hn⟩,?_⟩
  simp only [ore,Real.sqrt_sq hp.le,mul_div_cancel_right₀ _ hp.ne',←hx]
theorem opening (e:ℝ):IsOpen (mine e):=by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ha,hw,hi,hj,hc,hl,hn⟩
  have H (f:Tile→ℝ) (hf:Continuous f) (hh:0<f z):∀ᶠy in 𝓝 z,0<f y:=hf.continuousAt.eventually_const_lt hh
  filter_upwards [H _ (continuous_fst.fst) ha,H _ (continuous_fst.snd) hw,H _ (continuous_snd.fst) hi,H _ (continuous_snd.snd) hj,
    H (fun y=>c e y.1.1 y.1.2 y.2.1 y.2.2) (by unfold c;fun_prop) hc,
    H (fun y=>l e y.1.1 y.1.2 y.2.1 y.2.2) (by unfold l T;fun_prop) hl,
    H (fun y=>n e y.1.1 y.2.1 y.2.2) (by unfold n;fun_prop) hn] with y ha hw hi hj hc hl hn
  exact ⟨ha,hw,hi,hj,hc,hl,hn⟩
theorem operate (e:ℝ):ContinuousOn (ore e) (mine e):=by
  intro z hz
  have hn:Real.sqrt z.2.1≠0:=(Real.sqrt_pos.mpr hz.2.2.1).ne'
  apply ContinuousAt.continuousWithinAt
  unfold ore F
  apply continuousAt_pi.mpr
  intro i;fin_cases i <;>simp <;>fun_prop (disch:=assumption)

end Ore

end Chambers.Hinge

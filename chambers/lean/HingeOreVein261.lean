import HingeOreMine261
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

def shallow (e:ℝ):Set (ℝ×ℝ):={u|0<u.1 ∧ 0<u.2 ∧ u.2<1 ∧ e*T u.1 u.2<0}
def deep:Set (ℝ×ℝ):={u|1<u.1 ∧ 0<u.2 ∧ T u.1 u.2<0}
def region (e:ℝ):=shallow e ∪ {u|e=1 ∧ u∈deep}
theorem shelf (h:(A,W)∈shallow e): (band e A W).Nonempty:=by
  obtain ⟨ha,hw,hh,ht⟩:=h
  let k:= -(e*T A W)/2
  have hk:0<k:=by unfold k;linarith
  have hc:Continuous (fun i=>c e A W i (k*i)):=by unfold c;fun_prop
  have hn:Continuous (fun i=>n e A i (k*i)):=by unfold n;fun_prop
  have hj:0<c e A W 0 (k*0):=by simp [c];exact mul_pos (sub_pos.mpr hh) (sq_pos_of_pos ha)
  have hu:0<n e A 0 (k*0):=by simp [n];linarith
  obtain ⟨i,hi,hv,hr⟩:=(eventually_mem_nhdsWithin.and ((hc.continuousAt.eventually_const_lt hj).and
    (hn.continuousAt.eventually_const_lt hu) |>.filter_mono (show 𝓝[>] (0:ℝ)≤_ from nhdsWithin_le_nhds))).exists
  have hp:0<k*i:=mul_pos hk hi
  exact ⟨(i,k*i),hi,hp,hv,by rw [show l e A W i (k*i)=k*i by unfold k l;ring];exact hp,hr⟩
theorem identity (A W i j:ℝ):(1-T A W)*c 1 A W i j+W*(A+W)*l 1 A W i j+
    W*(-A*T A W-W)*n 1 A i j=(A-1)*(A+W)^2:=by unfold c l n T;ring
theorem trench (h:(A,W)∈deep):(band 1 A W).Nonempty:=by
  obtain ⟨ha,hw,ht⟩:=h
  have hu:0<1-T A W:=by linarith
  let i:=(1+A)/(1-T A W)
  let j:= -(T A W)*i
  have hi:0 < i:=div_pos (by linarith) hu
  have hj:0 < j:=mul_pos (neg_pos.mpr ht) hi
  have hl:l 1 A W i j=0:=by unfold l j;ring
  have hn:n 1 A i j=0:=by unfold n j;linarith only [show i*(1-T A W)=1+A from div_mul_cancel₀ _ hu.ne']
  have hh:=identity A W i j
  rw [hl,hn,mul_zero,mul_zero,add_zero,add_zero] at hh
  have hp:0<c 1 A W i j:=pos_of_mul_pos_right (hh.symm ▸ mul_pos (sub_pos.mpr ha) (sq_pos_of_pos (by linarith))) hu.le
  have hc:Continuous (c 1 A W i):=by unfold c;fun_prop
  obtain ⟨z,hz,hc⟩:=((show ∀ᶠz in 𝓝[<] j,z∈Ioo 0 j from Ioo_mem_nhdsLT hj).and
    ((hc.continuousAt.eventually_const_lt hp).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨(i,z),hi,hz.1,hc,by unfold l at hl ⊢;linarith [hz.2],by unfold n at hn ⊢;linarith [hz.2]⟩
theorem necessary (he:e=1 ∨ e= -1) (ha:0<A) (hw:0<W) (hb:(i,j)∈band e A W):
    (A,W)∈region e:=by
  obtain ⟨hi,hj,hc,hl,hn⟩:=hb
  have ht:e*T A W<0:=neg_of_mul_neg_left (by unfold l at hl;linarith only [hl,hj]:e*T A W*i<0) hi.le
  rcases lt_or_ge W 1 with hh|hh
  · exact Or.inl ⟨ha,hw,hh,ht⟩
  rcases he with rfl|rfl
  swap
  · unfold T at ht;linarith
  rw [one_mul] at ht
  have hu:0<(-A*T A W-W)*i:=by
    have he:0<j*A-W*i:=pos_of_mul_pos_right (by
      unfold c at hc;linarith only [hc,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (sq_nonneg A)] :0<W*(j*A-W*i)) hw.le
    unfold l at hl
    linarith only [he,mul_pos ha hl]
  have hj:=pos_of_mul_pos_left hu hi.le
  have hv:0<1-T A W:=by linarith
  have hm:0<(A-1)*(A+W)^2:=by rw [←identity A W i j];positivity
  exact Or.inr ⟨rfl,sub_pos.mp (pos_of_mul_pos_left hm (sq_nonneg _)),hw,ht⟩
theorem projection (he:e=1 ∨ e= -1):Prod.fst '' mine e=region e:=by
  ext ⟨A,W⟩
  constructor
  · rintro ⟨⟨u,i,j⟩,⟨ha,hw,hc⟩,rfl⟩;exact necessary he ha hw hc
  rintro (h|⟨rfl,h⟩)
  · obtain ⟨v,hv⟩:=shelf h;exact ⟨((A,W),v),⟨h.1,h.2.1,hv⟩,rfl⟩
  obtain ⟨v,hv⟩:=trench h;exact ⟨((A,W),v),⟨zero_lt_one.trans h.1,h.2.1,hv⟩,rfl⟩

end Ore

end Chambers.Hinge

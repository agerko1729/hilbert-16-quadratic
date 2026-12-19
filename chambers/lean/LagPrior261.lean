import AscendBasinParcel261
import FourCycles.WeakReverse
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Lag
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J:ℝ}

variable {F:FourCycles.Field}
def Rise (F:FourCycles.Field) (m:Plane):=∀ x:ℝ,0<x → 0<(F.eval (launch m x)).2
def Comes (F:FourCycles.Field) (m:Plane) (D:ℝ):=∀ x∈Ioc 0 D,∃ y:ℝ,0<y ∧ y≠D ∧
  F.FirstHit (markRay m) (launch m y) (launch m x)
def Prior (F:FourCycles.Field) (m:Plane) (J:ℝ):=∃D>J,Comes F m D
theorem above (he:F.eval m=0) (hr:Rise F m) (hJ:HasRay F m J) (hd:rayReturn F m J<J)
    (h:Prior F m J):∃ R,J<R ∧ (∀ t∈Icc J R,HasRay F m t) ∧ R<rayReturn F m R:=by
  obtain ⟨D,hD,h⟩:=h
  let v:=rayReturn F.reverse m
  let x:=rayReturn F m J
  have hv:v x=J:=hJ.reverse.2
  have hw (t:ℝ) (ht:t∈Icc x D):HasRay F.reverse m t ∧ HasRay F m (v t) ∧
      rayReturn F m (v t)=t ∧ v t≠D:=by
    have ht':0<t:=hJ.pos'.trans_le ht.1
    obtain ⟨y,hy,hn,hh⟩:=h t ⟨ht',ht.2⟩
    have hu:=FourCycles.rayReturn_eq ht' hh
    have hc:HasRay F m y:=⟨hy,hu.symm ▸ ht',(hr y hy).ne',by rw [hu];exact (hr t ht').ne',by rwa [hu]⟩
    obtain ⟨h₁,h₂⟩:=hc.reverse
    rw [hu] at h₁ h₂
    change v t=y at h₂
    exact ⟨h₁,h₂.symm ▸ hc,h₂.symm ▸ hu,h₂.symm ▸ hn⟩
  have hz:F.reverse.eval m=0:=by rw [FourCycles.Field.eval_reverse,he,neg_zero]
  have hc:ContinuousOn v (Icc x D):=fun _ ht=>((hw _ ht).1.regular hz).1.continuousAt.continuousWithinAt
  have hm:StrictMonoOn v (Icc x D):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro t ht
    have H:=(hw t (interior_subset ht)).1
    obtain ⟨T,hT,z,h₀,h₁,hz',hi⟩:=H.hit
    have hf:=(FourCycles.rayReturn_arc hz H.pos H.pos' H.start H.stop hT h₀ h₁ hz' hi).2.2
    rw [h₀,h₁,FourCycles.Field.eval_reverse,FourCycles.Field.eval_reverse] at hf
    exact pos_of_mul_neg_left (hf.trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos (hr _ H.pos))))
      (neg_nonpos.mpr (hr _ H.pos').le)
  have hx:x<D:=hd.trans hD
  have hy:=right_mem_Icc.mpr hx.le
  have hp:J<v D:=hv.symm.trans_lt (hm (left_mem_Icc.mpr hx.le) hy hx)
  have hcov:∀t∈Icc J (v D),∃r∈Icc x D,v r=t:=by
    rw [←hv];exact intermediate_value_Icc hx.le hc
  refine ⟨v D,hp,?_,?_⟩
  · intro t ht
    obtain ⟨r,hr,rfl⟩:=hcov t ht
    exact (hw _ hr).2.1
  rw [(hw _ hy).2.2.1]
  by_contra! hn
  obtain ⟨r,hr,he⟩:=hcov D ⟨hD.le,hn⟩
  exact (hw _ hr).2.2.2 he
end Chambers.Lag
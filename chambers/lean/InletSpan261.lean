import InletHeart261

/-! The negative first-coefficient sheet in the split case
    selects at most one double chamber. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet}
def lerp (x y t:ℝ):=(1-t)*x+t*y
theorem increasing {x' y':ℝ} (ht:t∈Icc (0:ℝ) 1) (hx:x<x') (hy:y<y'):lerp x y t<lerp x' y' t:=by
  rcases ht.1.eq_or_lt with rfl|h
  · simpa [lerp]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht.2)) (mul_lt_mul_of_pos_left hy h)
@[simp] theorem same (x t:ℝ):lerp x x t=x:=by unfold lerp;ring
theorem reciprocal (ht:t∈Icc (0:ℝ) 1) (hx:x<1) (hy:y<1):
    1/(1-lerp x y t)≤lerp (1/(1-x)) (1/(1-y)) t:=by
  have he:lerp x y t<1:=by simpa using increasing ht hx hy
  have hx':=sub_pos.mpr hx
  have hy':=sub_pos.mpr hy
  apply (div_le_iff₀ (sub_pos.mpr he)).mpr
  have hn:lerp (1/(1-x)) (1/(1-y)) t*(1-lerp x y t)=1+t*(1-t)*(x-y)^2/((1-x)*(1-y)):=by
    unfold lerp;field_simp;ring
  rw [hn]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)) (mul_pos hx' hy').le)
def combine (a b:Sheet) (s t:ℝ):Sheet:=((s,lerp a.u b.u t),(lerp a.v b.v t,lerp a.w b.w t))
theorem endpoints (a b:Sheet) (s:ℝ):combine a b s 0=a.changeQ s ∧ combine a b s 1=b.changeQ s:=by
  simp [combine,changeQ,lerp,v,w]
theorem Stair.combine' (ha:a.Stair) (hb:b.Stair) (ht:t∈Icc (0:ℝ) 1):(combine a b s t).Stair:=by
  exact ⟨increasing ht ha.1 hb.1,(increasing ht ha.2.1 hb.2.1).trans_eq (same _ _),
    (same _ _).symm.trans_lt (increasing ht ha.2.2.1 hb.2.2.1),
    (increasing ht ha.2.2.2 hb.2.2.2).trans_eq (same _ _)⟩
theorem Heart.blend (h:a.Heart) (k:b.Heart) (ht:t∈Icc (0:ℝ) 1):(combine a b 0 t).sign<0:=by
  have hh:lerp a.V b.V t<1/2:=by simpa using increasing ht h.zero k.zero
  have hv:=h.split.1.trans one_pos
  have hw:=k.split.1.trans one_pos
  have h₁:=reciprocal ht (h.stair.1.trans hv) (k.stair.1.trans hw)
  have h₂:=reciprocal ht hv hw
  have h₃:=reciprocal ht h.split.2.2 k.split.2.2
  change ((1+2*0)+(1+2*0-0*_))*((1/(1-lerp a.u b.u t)+1/(1-lerp a.v b.v t)+1/(1-lerp a.w b.w t)-1)+0)-(1+2*0)<0
  unfold V lerp at hh
  unfold lerp at h₁ h₂ h₃ ⊢
  linarith only [hh,h₁,h₂,h₃]
theorem Stair.smooth (h:a.Stair):ContinuousAt sign a:=by
  have hh:1-a.u≠0:=(sub_pos.mpr ((h.1.trans h.2.1).trans one_pos)).ne'
  have hi:1-a.v≠0:=(sub_pos.mpr (h.2.1.trans one_pos)).ne'
  have hj:1-a.w≠0:=(sub_pos.mpr h.2.2.2).ne'
  unfold sign Z V B P q u v w
  fun_prop (disch:=assumption)
theorem Heart.bridge (h:a.Heart) (k:b.Heart):
    ∃s,0<s ∧ s≤a.q ∧ s≤b.q ∧ ∀t∈Icc (0:ℝ) 1,(combine a b s t).Heart:=by
  have hc:Continuous (fun z:ℝ×ℝ=>combine a b z.1 z.2):=by unfold combine lerp;fun_prop
  have he:∀ᶠ s in 𝓝 (0:ℝ),∀t∈Icc (0:ℝ) 1,(combine a b s t).sign<0:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hd:ContinuousAt (fun z:ℝ×ℝ=>(combine a b z.1 z.2).sign) (0,t):=
      (h.stair.combine' k.stair ht).smooth.comp (f:=fun z:ℝ×ℝ=>combine a b z.1 z.2) (x:=(0,t)) hc.continuousAt
    exact hd.eventually_lt_const (h.blend k ht)
  have hi:∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 (min a.q b.q):=Ioo_mem_nhdsGT (lt_min h.valid.1.1 k.valid.1.1)
  obtain ⟨s,hs,he⟩:=(hi.and (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hl,hr⟩:=lt_min_iff.mp hs.2
  refine ⟨s,hs.1,hl.le,hr.le,fun t ht=>?_⟩
  have hg:=(h.stair.combine' k.stair (s:=s) ht)
  exact ⟨hg.valid ⟨hs.1,hl.trans h.valid.1.2⟩,hg.2,he t ht⟩
theorem Heart.join (ha:a.Heart) (hb:b.Heart) (hf:a.Carries f) (hg:b.Carries g):JoinedIn U f g:=by
  obtain ⟨s,hs,hl,hr,he⟩:=ha.bridge hb
  have hc:Continuous (combine a b s):=by unfold combine lerp;fun_prop
  have hin:∀c∈combine a b s '' Icc (0:ℝ) 1,c.Supported:=by
    rintro _ ⟨t,ht,rfl⟩;exact (he t ht).supported
  exact ((ha.goes hf hs hl).transfer (isPreconnected_Icc.image _ hc.continuousOn) hin
    ⟨0,by simp,(endpoints a b s).1⟩ ⟨1,by simp,(endpoints a b s).2⟩).unique (hb.goes hg hs hr)
def Origin (f:Coeff):=∃a:Sheet,a.Heart ∧ a.Carries f
theorem Origin.join (h:Origin f) (k:Origin g):JoinedIn U f g:=by
  obtain ⟨a,h,hf⟩:=h;obtain ⟨b,k,hg⟩:=k;exact h.join k hf hg
theorem start (h:a.Valid) (hs:a.Split) (he:a.sign≤0) (hf:a.Carries f):Origin f:=by
  have hc:Continuous a.changeQ:=by unfold changeQ;fun_prop
  have hn:∀ᶠ t in 𝓝 a.q,(a.changeQ t).Carries f:=(hc.tendsto _).eventually hf.near
  have ht:∀ᶠ t in 𝓝[<] a.q,t∈Ioo 0 a.q:=Ioo_mem_nhdsLT h.1.1
  obtain ⟨t,ht,hk⟩:=(ht.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  have hh:a.Stair:=⟨h.2.1,hs⟩
  exact ⟨_,⟨hk.choose,hs,hh.lower h he ht.1.le ht.2⟩,hk⟩
end Sheet

end Chambers.Sct.Inlet

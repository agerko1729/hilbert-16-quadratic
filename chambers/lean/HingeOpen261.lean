import HingeMarch261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
theorem blow (f:Coeff) (z v:Plane) (t:ℝ):
    vel f (z+t • v)=vel f z+t • act (jac f z) v+t^2 • hom f v 0:=by
  ext <;>simp [vel,hom,jac,act] <;>ring
theorem chord_zero (hl:leadingTag f= -2) (hz:vel f z=0) (hj:det f z≠0)
    (hn:v≠0) (ha:ang f v=0) (hs:spin f z v=0):∃w,vel f w=0 ∧ w≠z ∧ atEdge f z w=0:=by
  obtain ⟨k,hk⟩:=Sector.parallel hn (show wedge v (hom f v 0)=0 from ha)
  obtain ⟨l,hw⟩:=Sector.parallel hn (show wedge v (act (jac f z) v)=0 from hs)
  have h₁:k≠0:=fun he=>leading_of_good_infinity (SaddleForm.infinity_good hl) v hn (by rw [hk,he,_root_.zero_smul])
  have h₂:l≠0:=fun he=>SaddleForm.nonzero_act ((determinant_jac f z).trans_ne hj) hn (by rw [hw,he,_root_.zero_smul])
  let t:= -l/k
  refine ⟨z+t • v,?_,?_,?_⟩
  · rw [blow,hz,zero_add,hw,hk,smul_smul,smul_smul,←add_smul,
      show t*l+t^2*k=0 by unfold t;field_simp;ring,_root_.zero_smul]
  · intro he
    exact smul_ne_zero (div_ne_zero (neg_ne_zero.mpr h₂) h₁) hn (add_left_cancel (he.trans (add_zero z).symm))
  rw [atEdge,add_sub_cancel_left,scale,hs,mul_zero]
theorem lift (hl:leadingTag f= -2) (hm:vel f m=0) (hd:Direct f m) (he:eligible f m z) (ha:All f z):Aligned f z:=by
  intro v hn hv
  apply lt_of_le_of_ne (ha v hv)
  intro hh
  obtain ⟨w,hw,hk,hl⟩:=chord_zero hl he.1 he.2.1.ne hn hv hh.symm
  rcases eq_or_ne w m with rfl|hn
  · exact ((flip he.1 hm).trans_lt (neg_neg_of_pos (hd _ (sub_ne_zero.mpr hk.symm)))).ne hl
  exact (he.2.2.2 _ hw hk hn).ne' hl
theorem track {X:Type*} [TopologicalSpace X] {I:Set X} (hp:IsPreconnected I)
    {P:X→Coeff} (hc:ContinuousOn P I) (ht:∀s∈I,leadingTag (P s)= -2 ∧ vel (P s) m=0 ∧
      Direct (P s) m ∧ eligible (P s) m z) {a b:X} (ha:a∈I) (hb:b∈I) (hd:Aligned (P a) z):
    Aligned (P b) z:=by
  refine walk hp (D:=fun s=>Aligned (P s) z) ?_ ha hb hd
  intro s hs
  have hh:Tendsto (fun t=>(P t,z)) (𝓝[I] s) (𝓝 (P s,z)):=(hc _ hs).prodMk_nhds tendsto_const_nhds
  by_cases h:Aligned (P s) z
  · exact (hh.eventually h.near).mono fun t ht=>iff_of_true ht h
  obtain ⟨hl,hm,hj,he⟩:=ht s hs
  have hk:∀ᶠt in 𝓝[I] s,¬Aligned (P t) z:=by
    by_contra! hn
    exact h (lift hl hm hj he (All.limit hl (hh.frequently (hn.mono fun _ hw=>hw.all))))
  exact hk.mono fun _ ht=>iff_of_false ht h

end Chambers.Hinge

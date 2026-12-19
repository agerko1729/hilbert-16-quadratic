import PorticoLift261
import PorticoSmooth261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {Z:Plane→ℝ}
def Factor (Z:Plane→ℝ):=∀p,∃V:Plane→Plane,ContDiff ℝ 1 V ∧ ∀q,wedge (V q) (q-p)=Z q-Z p
def Weigh (f:Coeff) (Z:Plane→ℝ) (K:Set Plane):=∃(V:Plane→Plane)(H:Plane→ℝ),ContDiff ℝ 1 V ∧ ContDiff ℝ 1 H ∧
    (∀p,0≤H p) ∧ (∀p,wedge (V p) (vel f p)=H p*Z p) ∧ ∀p∈K,0<H p
lemma Weigh.subset (h:Weigh f Z K) {J:Set Plane} (hh:J⊆K):Weigh f Z J:=by
  obtain ⟨V,H,hv,hc,h₁,h₂,h₃⟩:=h;exact ⟨V,H,hv,hc,h₁,h₂,fun x h=>h₃ x (hh h)⟩
lemma Weigh.union (h:Weigh f Z K) {J:Set Plane} (hh:Weigh f Z J):Weigh f Z (K∪J):=by
  obtain ⟨V,H,hv,hc,h₁,h₂,h₃⟩:=h
  obtain ⟨W,G,hw,hg,g₁,g₂,g₃⟩:=hh
  refine ⟨_,_,hv.add hw,hc.add hg,fun p=>add_nonneg (h₁ p) (g₁ p),fun p=>?_,fun p hp=>?_⟩
  · simp only [wedge,Prod.fst_add,Prod.snd_add] at *;linear_combination h₂ p+g₂ p
  exact hp.elim (fun h=>add_pos_of_pos_of_nonneg (h₃ p h) (g₁ p))
    (fun h=>add_pos_of_nonneg_of_pos (h₁ p) (g₃ p h))
lemma motion (h:ContDiff ℝ 1 Z):Weigh f Z {p|vel f p≠0}:=by
  let V:=fun p=> -Z p • perp (vel f p)
  let H:=fun p=>Affine.sq (vel f p)
  refine ⟨V,H,by unfold V perp vel hom;fun_prop,by unfold H Affine.sq vel hom;fun_prop,?_,?_,?_⟩
  · intro p;unfold H Affine.sq;positivity
  · intro p;unfold H V;rw [wedge_scale₁,wedge_flip,wedge_perp];ring
  exact fun _ h=>sq_pos h
def blend (f:Coeff) (p q:Plane):=jac f ((1/2:ℝ) • (p+q))
lemma blend_value (f:Coeff) (p q:Plane):act (blend f p q) (q-p)=vel f q-vel f p:=by
  ext <;> simp [blend,jac,vel,hom,act] <;> ring
lemma blend_det:determinant (blend f p p)=det f p:=by
  simp [determinant,wedge,blend,jac,det];ring
lemma anchor (h:Factor Z) (he:vel f p=0) (hd:det f p≠0) (hz:Z p=0):Weigh f Z {p}:=by
  obtain ⟨V,hV,ha⟩:=h p
  let T:=fun q=>determinant (blend f p q)
  let V' :=fun q=>T q • act (blend f p q) (V q)
  have hT:ContDiff ℝ 1 T:=by unfold T determinant wedge blend jac;fun_prop
  refine ⟨V',_,by unfold V' act blend jac;fun_prop,hT.pow 2,fun _=>sq_nonneg _,fun q=>?_,?_⟩
  · have hu:act (blend f p q) (q-p)=vel f q:=by rw [blend_value,he,sub_zero]
    unfold V';rw [wedge_scale₁,←hu,act_wedge,ha,hz,sub_zero]
    unfold T;ring
  intro u hu;rw [mem_singleton_iff] at hu;subst u;change 0<determinant (blend f p p)^2;rw [blend_det];exact sq_pos_of_ne_zero hd
lemma weighed (hz:ContDiff ℝ 1 Z) (h:Factor Z) (hf:(zeros f).Finite)
    (h₀:∀p∈K,vel f p=0→det f p≠0 ∧ Z p=0):Weigh f Z K:=by
  have ht (J:Set Plane) (hh:J.Finite):J⊆zeros f∩K→Weigh f Z J:=by
    induction J,hh using Set.Finite.induction_on with
    | empty=>exact fun _=>(motion (f:=f) hz).subset (empty_subset _)
    | @insert a J ha hh ih=>
      intro hp
      obtain ⟨he,hm⟩:=hp (mem_insert a J)
      obtain ⟨hd,hc⟩:=h₀ _ hm he
      exact (anchor h he hd hc).union (ih ((subset_insert ..).trans hp))
  apply ((ht _ (hf.inter_of_left K) subset_rfl).union (motion hz)).subset
  intro p hp;by_cases he:vel f p=0
  · exact .inl ⟨he,hp⟩
  exact .inr he
theorem divide (h:Weigh f Z K) (hc:IsCompact K):
    ∃V:Plane→Plane,ContDiff ℝ 1 V ∧ ∀p∈K,∀ᶠq in 𝓝 p,wedge (V q) (vel f q)=Z q:=by
  obtain ⟨V,H,hV,hH,hn,he,hp⟩:=h
  have ht:∀ᶠr in 𝓝 (0:ℝ),∀p∈K,r<H p:=hc.eventually_forall_of_forall_eventually fun p hp'=>
    continuousAt_fst.eventually_lt (hH.continuous.continuousAt.comp continuousAt_snd) (hp p hp')
  obtain ⟨r,hr,ht⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (ht.filter_mono nhdsWithin_le_nhds)).exists
  let L:=fun q=>H q+block (r-H q)
  have hl:ContDiff ℝ 1 L:=hH.add (block_smooth.comp (contDiff_const.sub hH))
  have ha (q):L q≠0:=by
    rcases (hn q).eq_or_lt with hh|hh
    · simp only [L,←hh,zero_add,sub_zero];exact (block_pos hr).ne'
    exact (add_pos_of_pos_of_nonneg hh (block_nonneg _)).ne'
  refine ⟨fun q=>(L q)⁻¹ • V q,(hl.inv ha).smul hV,fun p hp'=>?_⟩
  filter_upwards [hH.continuous.continuousAt.eventually_const_lt (ht p hp')] with q hq
  have hu:L q=H q:=by simp [L,block_zero (sub_nonpos.mpr hq.le)]
  rw [wedge_scale₁,he,←hu,inv_mul_cancel_left₀ (ha q)]
end Chambers.Portico

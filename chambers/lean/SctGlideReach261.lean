import SctGlideLaws261
import SctGlideRoad261
import SctHigh261

/-! Short straight steps remain available throughout
    the closure of the accessible set, as long as
    the algebraic constraints are strict. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Glide
open Cut
variable {P : Base} {f : Coeff}
def chamber (P : Base) := Signs P ∧ 0<P.a ∧ 0<S P ∧ P.d<0 ∧ 0<P.first
def fixZ (P : Base) := (RawBase.lift P.op.1).op
theorem field_fix (P : Base) : (fixZ P).W=P.W := by simp [fixZ,RawBase.lift,RawBase.embed,Base.op,Base.W,Base.a,Base.b,Base.d,Base.h]
theorem chamber.gap (h : chamber P) : FieldGap P :=
    ⟨h.2.1,by rw [neg_sq];exact sub_pos.mp h.2.2.1⟩
theorem chamber.good (h : chamber P) (hn : 0≤N P) : Good P :=
    ⟨h.gap,h.1.2.1,h.1.2.2.1,h.1.1,hn,h.2.2.2.2,h.2.2.2.1⟩
theorem chamber.valid (h : chamber P) : (RawBase.lift P.op.1).Valid := by
  have hd:=h.2.2.2.1
  have hf:=h.2.2.2.2;rw [ell] at hf
  have hb:=SecWeak.Gap.bpos h.gap
  have he : c P<0:=neg_of_mul_neg_right (by linarith only [hf,mul_neg_of_pos_of_neg (show 0<1+P.b by positivity) hd]) h.1.1.le
  have hh:=h.1.2.2.2.2.2.2.2
  have h₀ : 0<RawBase.poly P.op.1 0:=by change 0<P.op.cubic 0;simp [Base.cubic,Base.op,Base.d,Base.h];unfold c Base.d Base.h at he;linarith only [he]
  have h₁ : RawBase.poly P.op.1 1<0:=by
    change 1^3-(-P.d)*1^2+(1+P.b-P.a)*1+(-P.h-(-P.d))<0
    unfold c at hh;linarith only [hh]
  obtain ⟨u,hu,hv⟩:=RawBase.descend zero_lt_one h₀ h₁
  exact hv.valid hu.1 (by change SecWeak.Gap P.a P.b (- -P.h);simpa [SecWeak.Gap,FieldGap] using h.gap)
theorem chamber.ready (h : chamber P) : Ready P := by
  have hv:=h.valid.route (show P.op.first<0 by rw [Base.op_first];exact neg_neg_of_pos h.2.2.2.2)
  change Constrict.Route (fixZ P).W at hv
  rw [field_fix] at hv
  exact ⟨h.gap,hv⟩

theorem chamber.result (h : chamber P) (hk : N P<0) (hs : Own f P) : Base.negativeAccess f := by
  have hv : (fixZ P).Loose:=h.valid.loose.op
  have hr : (fixZ P).a<3*(fixZ P).b+6:=by
    change P.a<3*P.b+6;unfold N at hk;linarith only [hk]
  exact hv.cross (neg_neg_of_pos h.valid.pos) (by rw [field_fix];exact ⟨hs.1,hs.2.2⟩) (hv.small hr)

theorem ca : Continuous Base.a:=by unfold Base.a;fun_prop
theorem cd : Continuous Base.d:=by unfold Base.d;fun_prop
theorem cs : Continuous S:=by unfold S Base.a Base.b Base.h;fun_prop
theorem cn : Continuous N:=by unfold N Base.a Base.b;fun_prop
theorem open_chamber : IsOpen {P|chamber P} :=
  open_signs.inter ((isOpen_lt continuous_const ca).inter ((isOpen_lt continuous_const cs).inter
    ((isOpen_lt cd continuous_const).inter (isOpen_lt continuous_const Base.cont_first))))

def step (P D : Base) (s : ℝ) := P-s • D
theorem start (P D : Base) : step P D 0=P:=by simp [step]
theorem incoming (P D : Base) (u : ℝ) : HasDerivAt (fun x=>step P D (u-x)) D 0:=by
  have h:=(hasDerivAt_id' (0:ℝ)).const_sub u
  simpa only [step,neg_smul,one_smul,neg_neg] using ((h.smul_const D).const_sub P)

theorem chamber.march (h : chamber P) (hn : 0≤N P) (hp : P∈closure {Q|Own f Q})
    (ho : (field f).cycles.encard=1) {U : Set Base} (hu : IsOpen U)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ),step P (E P) t∈U) : ∃ Q∈U,chamber Q ∧ Own f Q := by
  let F:=fun x:Base×ℝ=>step x.1 (E P) x.2
  have hc : Continuous F:=by unfold F step;fun_prop
  have ht : Tendsto F (𝓝 (P,0)) (𝓝 P):=by simpa [F,start] using hc.tendsto (P,0)
  have hx:= (ht.eventually (open_chamber.eventually_mem h)).and
    ((ht.prodMk_nhds (tendsto_const_nhds (x:=E P))).eventually (h.good hn).strict)
  rw [nhds_prod_eq] at hx
  obtain ⟨A,hA,T,hT,hx⟩:=eventually_prod_iff.mp hx
  obtain ⟨a,b,hab,hb⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨u,hu',he⟩:=((show ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioo 0 b from Ioo_mem_nhdsGT hab.2).and he).exists
  have ht : ∀ᶠ Q in 𝓝 P,step Q (E P) u∈U:=
    ((show Continuous (fun Q=>step Q (E P) u) by unfold step;fun_prop).tendsto P).eventually (hu.eventually_mem he)
  obtain ⟨Q,hQ,hA,hu⟩:=((mem_closure_iff_frequently.mp hp).and_eventually (hA.and ht)).exists
  let L:=step Q (E P)
  have hr (x) (hh : x∈Icc 0 u) := hx hA (hb ⟨hab.1.trans_le hh.1,hh.2.trans_lt hu'.2⟩)
  have hv (x) (hh : x∈Icc 0 u) : chamber (L x):=(hr _ hh).1
  have hc : Continuous L:=by unfold L step;fun_prop
  refine ⟨L u,hu,hv _ (right_mem_Icc.mpr hu'.1.le),passage hu'.1.le hc.continuousOn
    (fun _ h=>(hv _ h).ready) ?_ (by rw [show L 0=Q from start ..];exact hQ) ho⟩
  intro x hx
  have hh:=Ioc_subset_Icc_self hx
  obtain ⟨V,hV⟩:=(hr _ hh).2 (hv _ hh).gap
  exact ⟨_,V,incoming Q _ _,hV⟩
end Chambers.Sct.Glide

import SctCenterScore261

/-! Only a low-index resonance with large positive
    damping asymmetry can interrupt a weak climb. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Chambers.Affine
open FourCycles (Params)
open Node.Elliptic (Related)
variable {P Q : Base} {f : Coeff} {t : ℝ}

def resonance (P : Base) := P.first=0 ∧ P.index≤1/3 ∧ (4-2*P.index)≤(1+2*P.index)*P.lag

theorem Valid.shallowAt (v : P.Valid) (h : P.first≤0) (hr : ¬P.resonance) :
    OpenShallow (P.prepared 0) := by
  let c:=P.model
  have hc:=v.face (t:=0) le_rfl
  rcases le_or_gt c.B 0 with hb|hb
  · apply hc.damping
    have he := v.centered.linear
    change (1+2*c.q)*P.cx+c.d+c.B*P.cy=0 at he
    have hq : 0<c.q := hc.positive.pos
    have hy : 0<P.cy := by unfold cy;positivity
    have hx : P.cx<0 := by
      unfold cx
      have hz:=v.pos;have hk:=v.slope
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hz) (by positivity)) hk
    change 0<c.d
    linarith only [he,mul_neg_of_pos_of_neg (show 0<1+2*c.q by positivity) hx,
      mul_nonpos_of_nonpos_of_nonneg hb hy.le]
  obtain ⟨w⟩ := hc.positive.pos_roots hb
  apply hc.shallow_of hb w
  rcases h.eq_or_lt with h|h
  · rcases le_or_gt P.index (1/3) with hn|hn
    · left
      have hl := lt_of_not_ge (fun e => hr ⟨h,hn,e⟩)
      have ha : 0<w.params.A := div_pos w.hr w.hs
      have eq : w.params.q=P.index := v.spec.1
      unfold Params.p Params.pStar Params.k
      have ha' : w.params.A=P.lag := v.delay w
      rw [div_lt_iff₀ (by positivity),eq,ha']
      linarith only [hl]
    right;left;exact hn.trans_eq v.spec.1.symm
  exact .inr (.inr (.inl (v.pressure_neg w h)))

def resonanceFree (P : Base) := ∀ x∈Ico P.z 0,P.openAt x → ¬(P.along x).op.resonance

theorem open_shallow : IsOpen {g | OpenShallow g} := by
  apply isOpen_iff_mem_nhds.mpr
  exact fun _ h => eventually_eventually_nhds.mpr h

theorem contOpp : Continuous (fun P : Base => P.op.prepared 0) := by
  unfold prepared w k op a b d h z
  apply continuous_pi;intro i;fin_cases i <;> simp <;> fun_prop

theorem Loose.cross (v : P.Loose) (hz : P.z<0) (he : Related f P.W ∧ Constrict.Stored P.W)
    (hr : P.resonanceFree) : negativeAccess f := by
  rcases lt_or_ge P.first 0 with h₀|h₀
  · exact v.finish hz h₀ he
  obtain ⟨t,ht,hf,hv⟩ := v.slope_target hz (v.peg_sign hz he.2.trap)
  have hi : StrictAntiOn (fun x => (P.along x).first) (Icc P.z t) := by
    intro x hx y hy hh
    have h := descending (fun u hu => hv u (Ioo_subset_Icc_self hu)) hx hy hh
    change SecWeak.ell P.a P.b P.h (P.height y)<SecWeak.ell P.a P.b P.h (P.height x)
    unfold SecWeak.ell
    linarith only [mul_lt_mul_of_pos_left h (show 0<P.a+3*P.b by linarith only [v.gap.1,v.gap.bpos])]
  have hc := cont_first.comp P.cont_along
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' ht.1.le hc.continuousOn
    (show 0∈Icc ((P.along t).first) ((P.along P.z).first) from ⟨hf.le,by rw [v.along];exact h₀⟩)
  change (P.along s).first=0 at hs'
  have hsT := hs.2.lt_of_ne (fun e => hf.ne (e ▸ hs'))
  have hk {u : ℝ} (hu : u∈Icc P.z t) : (P.along u).Loose := ⟨v.gap,P.zero_at _,hv _ hu⟩
  have hb {u : ℝ} (hu : u∈Icc P.z t) (hl : u≤s) : OpenShallow ((P.along u).op.prepared 0) := by
    have hz := hu.2.trans_lt ht.2
    apply ((hk hu).op.valid (neg_pos.mpr hz)).shallowAt _ (hr _ ⟨hu.1,hz⟩ (hv _ hu))
    rw [op_first,neg_nonpos,←hs']
    exact hi.antitoneOn hu hs hl
  have hh : ∀ᶠ u in 𝓝 s, OpenShallow ((P.along u).op.prepared 0) :=
    ((contOpp.comp P.cont_along).tendsto _).eventually (open_shallow.eventually_mem (hb hs le_rfl))
  obtain ⟨l,r,hh,ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨u,hu,hq⟩ := exists_between (lt_min hsT hh.2)
  have hq := lt_min_iff.mp hq
  have hU : u∈Icc P.z t := ⟨hs.1.trans hu.le,hq.1.le⟩
  have hu' := hq.1.trans ht.2
  apply (hk hU).finish hu' ((hi hs hU hu).trans_eq hs')
  apply v.climb ⟨hU.1,hu'⟩ (fun x hx => hv _ ⟨hx.1,hx.2.trans hU.2⟩) _ he
  intro x hx
  rcases le_total x s with he|he
  · exact hb ⟨hx.1,hx.2.trans hU.2⟩ he
  exact ha ⟨hh.1.trans_le he,hx.2.trans_lt hq.2⟩

theorem Loose.standard (v : P.Loose) (hz : P.z<0) (ht : t∈Ioo 0 (P.stop 0))
    (hm : P.op.openBack) (hj : JoinedIn U f (P.F 0 t)) (ho : (field f).cycles.encard=1)
    (hr : P.first<0 ∨ P.resonanceFree) : negativeAccess f := by
  have hh := v.contract hz ht (fun s hs => (v.op.valid (neg_pos.mpr hz)).shallow hm (neg_nonpos.mpr hs.1)) hj ho
  rcases hr with hr|hr
  · exact v.finish hz hr hh
  exact v.cross hz hh hr

end Chambers.Sct.Base

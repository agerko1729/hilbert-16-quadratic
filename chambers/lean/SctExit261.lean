import SctSlope261

/-! An occupied contraction cannot end on a clean
    signed weak attractor in the opposite time.
    Raising a negative middle root at fixed secant
    data reaches negative first coefficient before
    a multiple direction or the invariant line. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Wheel Chambers.Affine
open Node.Elliptic (Related Sole Trap)
variable {f : Coeff} {P : Base} {s t : ℝ}

theorem Loose.peg_sign (v : P.Loose) (hz : P.z<0) (h : Trap P.W) : P.d≤0 := by
  by_contra! hd
  have hv := (v.op.valid (neg_pos.mpr hz)).matched (neg_neg_of_pos hd)
  have hp := P.op.value.trans_lt hv.2.2
  have hc := hv.2.1
  have he := hc.near (Hopf.cubic hc.zero hc.trace hc.positive hp.ne)
  have hh := ((bias_limit P.op.W (-1)).prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))).eventually he
  simp only [neg_one_mul] at hh
  have hr : Rotor P.W := SecWeak.rotor ..
  have ha := h.birth hr (v.gap.leading _) v.sole.simple v.sole.2.1
  obtain ⟨t,ht,hh,ha⟩ := (eventually_mem_nhdsWithin.and (hh.and ((bias_limit P.W 1).eventually ha))).exists
  rw [one_mul] at ha
  have hm := (hr.biased t).base
  have ht' : 0<tr (bias P.W t) 0 := by rw [bias_tr,W,(SecWeak.origin ..).2.1,zero_add];exact mul_pos two_pos ht
  obtain ⟨G,hG,_⟩ := (ha ⟨hm,ht'⟩).self_of_nhds hm
  have hn := (hh (by simp [bias_vel,hc.zero])).1 (mul_pos_of_neg_of_neg (by
    rw [bias_tr,hc.trace];linarith only [show 0<t from ht]) hp)
  rw [P.op_eq,←reverse_bias] at hn
  have hu := (reverse_good _).mp hn.1
  have he : (field (bias P.W t)).cycles.encard=0 := by
    change (sizes (bias P.W t) 0).1=0
    rw [←reverse_sizes];exact encard_eq_zero.mpr hn.2
  have hv : ¬neutral (bias P.W t) := fun e => (regular_iff _).mp hu (.inr (.inr (.inl e)))
  have hG := Return.orbit_isolated hv hG
  rw [encard_eq_zero.mp he] at hG;exact hG

theorem Loose.slope_target (v : P.Loose) (hz : P.z<0) (hd : P.d≤0) :
    ∃ t∈Ioo P.z 0, (P.along t).first<0 ∧ ∀ x∈Icc P.z t, P.openAt x := by
  have finish {s : ℝ} (hs : P.z<s) (he : s≤0) (hf : (P.along s).first<0) (hv : ∀ x∈Ico P.z s,P.openAt x) :
      ∃ t∈Ioo P.z 0, (P.along t).first<0 ∧ ∀ x∈Icc P.z t, P.openAt x := by
    have hh : ∀ᶠ t in 𝓝 s,(P.along t).first<0 :=
      (cont_first.comp P.cont_along).continuousAt.eventually_lt_const hf
    obtain ⟨t,ht,hf⟩ := ((show ∀ᶠ t in 𝓝[<] s,t∈Ioo P.z s from Ioo_mem_nhdsLT hs).and
      (hh.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t,⟨ht.1,ht.2.trans_le he⟩,hf,fun x hx => hv _ ⟨hx.1,hx.2.trans_lt ht.2⟩⟩
  by_cases hh : ∀ x∈Icc P.z 0, P.openAt x
  · have ht := descending (fun x hx => hh _ (Ioo_subset_Icc_self hx)) (left_mem_Icc.mpr hz.le)
      (right_mem_Icc.mpr hz.le) hz
    rw [v.height] at ht
    have h : P.height 0=P.h := by simp [Base.height]
    apply finish hz le_rfl _ (fun x hx => hh _ (Ico_subset_Icc_self hx))
    change SecWeak.ell P.a P.b P.h (P.height 0)<0
    rw [←h];unfold SecWeak.ell
    linarith only [mul_neg_of_pos_of_neg (show 0<1+P.b by linarith only [v.gap.bpos]) (ht.trans_le hd)]
  obtain ⟨s,hs,hb⟩ := v.block hh
  have hf := endpoint (P:=P.along s) v.gap (P.zero_at _) hb.2.1 hs (hb.trace hs) (right_mem_Icc.mpr zero_le_one)
  have hk := hf.2.2.2.1
  rw [((P.along s).moving 1).1,←hb.2.1] at hk
  rw [(P.along s).slide_one (P.zero_at _) hk] at hf
  exact finish hb.1 hs hf.2.2.1 hb.2.2

theorem Loose.climb (v : P.Loose) (ht : t∈Ico P.z 0) (he : ∀ x∈Icc P.z t, P.openAt x)
    (hx : ∀ x∈Icc P.z t, OpenShallow ((P.along x).op.prepared 0))
    (h : Related f P.W ∧ Constrict.Stored P.W) :
    Related f (P.along t).W ∧ Constrict.Stored (P.along t).W := by
  let g := fun x => (P.along x).W
  have hc : Continuous g := contW.comp P.cont_along
  have hu := mem_image_of_mem g (left_mem_Icc.mpr ht.1)
  rw [show g P.z=P.W by simp only [g,v.along]] at hu
  apply Constrict.continue_path h.2 h.1 (isPreconnected_Icc.image _ hc.continuousOn) hu
    (mem_image_of_mem g (right_mem_Icc.mpr ht.1))
  have hm := (descending (fun x hx => he x (Ioo_subset_Icc_self hx))).antitoneOn
  rintro _ ⟨x,hp,rfl⟩
  have hq : (P.along x).Loose := ⟨v.gap,P.zero_at _,he _ hp⟩
  have hv := hq.back (t:=0) (hp.2.trans_lt ht.2) ⟨le_rfl,by rw [stop,normC];positivity⟩
    (by rw [neg_zero];exact hx _ hp)
  rw [start] at hv
  exact ⟨hv,v.gap.turn (neg_le_neg ((hm (left_mem_Icc.mpr ht.1) hp hp.1).trans_eq v.height))⟩

end Chambers.Sct.Base

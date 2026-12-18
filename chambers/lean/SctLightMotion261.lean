import SctTransportGap261
import SctLightLine261

/-! Positive angular speed in the constant-mass
    deformation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open SecWeak.Contact (Variation)
variable (P : Base)

def X := P.d+3*P.a
def Y := P.mass+3*P.h+4*P.d/3
def Z := 3*P.b+4*P.mass/3
def reactionPos := SecWeak.Gap P.X P.Z P.Y

theorem reaction (t : ℝ) (p : Plane) :
    P.change.reaction t p=SecWeak.D (P.stripe t).X (P.stripe t).Z (P.stripe t).Y p := by
  have hb : P.change.gain t=1 := ((hasDerivAt_id' t).const_add P.b).deriv
  have hd : P.change.speed t=3 := by
    simpa only [Variation.speed,change,mul_one] using (((hasDerivAt_id' t).const_mul 3).const_add P.d).deriv
  have hh : P.change.push t= -4 := by
    simpa only [Variation.push,change,mul_one] using (((hasDerivAt_id' t).const_mul 4).const_sub P.h).deriv
  rw [Variation.reaction,hb,hd,hh]
  unfold Variation.density X Y Z
  rw [P.change_A,P.stripe_mass]
  unfold SecWeak.D stripe change a b h d
  ring

theorem discriminant (hg : SecWeak.Gap P.a P.b P.h) (hd : 0≤P.d) (ht : P.d<P.h)
    (ha : 3*P.b+6≤P.a) : P.reactionPos := by
  have hb:=hg.bpos
  have hh:=hd.trans_lt ht
  have hk : 0<P.mass := by unfold mass;linarith only [ha,hb]
  have hm : P.mass≤5*P.a/3 := by unfold mass;linarith only [ha]
  have h₁ : P.h≤7*P.a/6 := by
    have hu : P.b≤P.a/3 := by linarith only [ha]
    apply (sq_le_sq₀ hh.le (by have:=hg.1;positivity)).mp
    linarith only [hg.2,mul_le_mul_of_nonneg_left hu hg.1.le,sq_nonneg P.a]
  have h₂ : P.h≤7*P.mass/8 := by
    have hv : P.a+2*P.b≤6*P.mass/5 := by unfold mass;linarith only [ha,hb]
    have he := pow_le_pow_left₀ (show 0≤P.a+2*P.b by linarith only [ha,hb]) hv 2
    apply (sq_le_sq₀ hh.le (by positivity)).mp
    linarith only [hg.2,he,sq_nonneg (P.a-2*P.b),sq_nonneg P.mass]
  have h₃ : 7*P.a<16*P.a-P.mass-6*P.h := by linarith only [h₁,hm,hg.1]
  have h₄ : -6*P.mass≤12*P.b+8*P.mass/3-8*P.h-16*P.d/9 := by linarith only [h₂,ht,hb,hk]
  refine ⟨by unfold X;linarith only [hd,hg.1],?_⟩
  unfold X Y Z
  linarith only [hg.2,mul_lt_mul_of_pos_right h₃ hk,mul_le_mul_of_nonneg_right h₄ hd,
    mul_le_mul_of_nonneg_right (ht.le.trans h₁) hk.le]

theorem change_model (t : ℝ) : P.change.model t (P.change.D t)=(P.stripe t).op.W := by
  rw [Variation.model,P.change_A]
  simp [op,W,a,b,h,d,stripe,change]

def workable := SecWeak.Gap P.a P.b P.h ∧ P.first<0 ∧ P.d<P.h ∧ P.reactionPos

theorem open_workable : IsOpen {P : Base | P.workable} := by
  have h₁ : Continuous a := by unfold a;fun_prop
  have h₂ : Continuous b := by unfold b;fun_prop
  have h₃ : Continuous h := by unfold h;fun_prop
  have h₄ : Continuous d := by unfold d;fun_prop
  have h₅ : Continuous mass := by unfold mass;fun_prop
  have hX : Continuous X := by unfold X;fun_prop
  have hY : Continuous Y := by unfold Y;fun_prop
  have hZ : Continuous Z := by unfold Z;fun_prop
  have g {u v w : Base → ℝ} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
      IsOpen {P : Base | SecWeak.Gap (u P) (v P) (w P)} :=
    (isOpen_lt continuous_const hu).inter (isOpen_lt (hw.pow 2) ((continuous_const.mul hu).mul hv))
  exact (g h₁ h₂ h₃).inter ((isOpen_lt cont_first continuous_const).inter ((isOpen_lt h₄ h₃).inter (g hX hZ hY)))

variable {P} {t : ℝ}
theorem affordable.beyond (h : P.affordable) (v : P.Valid) (hd : 0≤P.d) (hu : 0≤P.excess) :
    ∃ s>P.excess, ∀ t∈Icc 0 s, (P.stripe t).workable := by
  have he {t : ℝ} (ht : t∈Icc 0 P.excess) : (P.stripe t).workable := by
    obtain ⟨hg,hf,hh⟩:=h.behaves v hd ht
    obtain ⟨hd,_,ha⟩:=h.arrive hd ht
    exact ⟨hg,hf,hh,(P.stripe t).discriminant hg hd hh ha⟩
  obtain ⟨l,r,hr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (P.stripe_cont.continuousAt.preimage_mem_nhds (open_workable.mem_nhds (he (right_mem_Icc.mpr hu))))
  obtain ⟨s,ht,hq⟩ := exists_between hr.2
  refine ⟨s,ht,fun t hk => ?_⟩
  rcases le_total t P.excess with hp|hp
  · exact he ⟨hk.1,hp⟩
  exact hs ⟨hr.1.trans_le hp,hk.2.trans_lt hq⟩

end Chambers.Sct.Base

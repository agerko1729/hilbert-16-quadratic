import BendFamily261
import BendEnd261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable {v : Well} {t z : ℝ} {K : Set Plane}
abbrev Segment (v : Well) (t z : ℝ) := Icc 0 (v.window t z)
theorem Base.start (h : v.Base) : v.stage t z 0=v ∧ v.knob t z 0=t := by
  have hh : v.line t z 0=v.raw t := by
    rw [v.terms h.unit]
    simp [line,Tuck.level,tuck,Well.gain,twist,speed,high,low]
  unfold stage knob
  rw [hh,show v.endA 0=v.a by simp [endA,high],Channel.root_pack h]
  exact ⟨rfl,h.mix _⟩

theorem Bend.flow (h : Bend v t z K) : Family (fun x : v.Segment t z => v.stage t z x) ∧
    Continuous (fun x : v.Segment t z => v.knob t z x) := by
  let X := v.Segment t z
  have hi : Continuous (fun x : X => (x:ℝ)) := continuous_subtype_val
  have hu : Continuous (fun x : X => v.gain x) := by unfold gain;fun_prop
  have h₁ : ∀x:X,v.gain x≠0 := fun x => (h.room x.2).gain.ne'
  have h₂ : ∀x:X,v.speed z x≠0 := fun x => (h.room x.2).speed.ne'
  have hv : Continuous (fun x : X => v.speed z x) := by
    unfold speed;apply Continuous.div _ hu h₁
    unfold high low;fun_prop
  have ht : Continuous (fun x : X => v.twist z x) := (hi.mul continuous_const |>.mul continuous_const).div hu h₁
  have ha : Continuous (fun x : X => v.endA x) := continuous_const.div
    (show Continuous (fun x:X => v.high x) by unfold high;fun_prop) (fun x => (h.room x.2).high.ne')
  have hq : Continuous (fun x : X => (v.line t z x).q) :=
    (continuous_const.add (continuous_const.mul hi)).div hu h₁
  have hd : Continuous (fun x : X => (v.line t z x).d) := by
    unfold line Tuck.level tuck
    dsimp only
    apply Continuous.div _ (hu.mul hv) (fun x => mul_ne_zero (h₁ x) (h₂ x))
    fun_prop
  have hC : Continuous (fun x : X => (v.line t z x).C) := by
    unfold line Tuck.level tuck
    dsimp only
    apply Continuous.div _ (hu.mul (hv.pow 2)) (fun x => mul_ne_zero (h₁ x) (pow_ne_zero _ (h₂ x)))
    fun_prop
  have hB : Continuous (fun x : X => v.knob t z x) := by
    unfold knob line Tuck.level tuck
    dsimp only
    apply Continuous.div _ (hu.mul hv) (fun x => mul_ne_zero (h₁ x) (h₂ x))
    fun_prop
  have hg : Continuous (fun x : X => (v.line t z x).g) := continuous_const
  have he : ∀x:X,(v.line t z x).q≠0 := fun x => (h.channel x.2).neg.ne
  have hS : Continuous (fun x : X => Channel.S (v.line t z x) (v.endA x)) :=
    (continuous_const.add ha).sub ((hg.mul hd).div hq he)
  have hP : Continuous (fun x : X => Channel.P (v.line t z x) (v.endA x)) := hC.div (hq.mul ha)
    (fun x => mul_ne_zero (he x) (zero_lt_one.trans (h.channel x.2).pos).ne')
  have hQ : Continuous (fun x : X => Channel.Q (v.line t z x) (v.endA x)) :=
    ((hS.pow 2).sub (continuous_const.mul hP)).sqrt
  exact ⟨⟨hq.neg,ha,(hS.sub hQ).div_const 2,(hS.add hQ).div_const 2,hg⟩,hB⟩

theorem identify {v u : Well} {s t : ℝ} (hv : v.Base) (ht : t^2<v.width)
    (hu : u.Base) (hs : s^2<u.width) (he : v=u) (hh : t=s) : Route hv ht=Route hu hs := by
  subst u;subst s;rfl

theorem Full.reaches (hf : v.Full t) (he : v.p≠1) :
    ∃ u : Well,∃ hu : u.Prime,u.g=v.g ∧ hu.route.Chooses (v.imageF t) := by
  obtain ⟨w⟩ := hf.2.2.1
  obtain ⟨z,K,h,hw⟩ := hf.bend he w
  let X := v.Segment t z
  let d := v.window t z
  let x : X := ⟨0,le_rfl,(h.span w).le⟩
  let y : X := ⟨d,(h.span w).le,le_rfl⟩
  let φ := fun x : X => Route (h.shape x.2) (h.narrow x.2)
  have hh := h.prime w hw
  have hc : Spoke.Route.Varies φ := h.flow.1.varies h.flow.2 (fun x => h.shape x.2) (fun x => h.narrow x.2)
  have ha : φ x=Route hf.1 hf.2.1 := identify _ _ _ _ h.base.start.1 h.base.start.2
  have hb : φ y=hh.route := identify _ _ _ _ rfl (h.close_time w)
  have hp : ∀u : X,(φ u).Works := by
    intro u
    rcases u.2.2.eq_or_lt with ht|ht
    · rw [show u=y from Subtype.ext ht,hb];exact hh.works
    exact h.works u.2 w hw ht
  let : PreconnectedSpace X := Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨_,hh,rfl,?_⟩
  rw [←hb]
  exact Spoke.Route.Chooses.transfer (φ:=φ) (ha.symm ▸ hf.chooses) hc isPreconnected_univ
    (fun u _ => hp u) (mem_univ x) (mem_univ y)

end Chambers.Flank.Well
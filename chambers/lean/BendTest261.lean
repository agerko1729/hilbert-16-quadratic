import BendDamp261
import BendPack261

/-! In the new nullcline polynomial the abscissa testing the
    opposite roots comes from an unchanged nullcline point. -/
open Set
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Wheel
open Offset (Raw)
variable {v : Well} {t z s x y : ℝ}

theorem Base.test (h : v.Base) (hs : v.Room z s) (hx : x≠0) (hy : y≠0)
    (hu : vel (v.tuck t z s).bend (v.pole x)=vel (v.F t) (v.pole x))
    (hv : (v.tuck t z s).height (v.pole x)=y⁻¹) :
    (v.tuck t z s).lift (v.pole x)=post (v.line t z s) y ∧
      (Flank.groove (v.raw t) x=0 → Flank.groove (v.line t z s) y=0) ∧
      (0<Flank.groove (v.raw t) x → 0<Flank.groove (v.line t z s) y) := by
  let w := v.tuck t z s
  have he : (vel w.bend (v.pole x)).2=0 := by
    rw [hu,F,v.terms h.unit];simp [Raw.make,vel,hom,pole,hx]
  obtain ⟨hr,hd⟩ := w.sign hs.gain hs.speed _ he
  let p := w.lift (v.pole x)
  have hp : p.2=y⁻¹ := hv
  have ho : p=post w.level y := by
    refine Prod.ext ?_ hp
    change (vel w.level.make p).2=0 at hr
    simp [vel,hom,Raw.make,hp] at hr
    change p.1= -w.level.g*y
    field_simp at hr
    linarith only [hr]
  have hz : (v.raw t).g=v.g := by rw [v.terms h.unit]
  have he₁ := groove_at (v.raw t) (hz.symm ▸ h.unit) hx
  have he₂ := groove_at w.level h.unit hy
  rw [show post (v.raw t) x=v.pole x from by simp [pole,post,hz]] at he₁
  have hf : 0<w.D^2/w.r := div_pos (sq_pos_of_pos hs.speed) hs.gain
  rw [hu] at hd
  change (vel (v.F t) (v.pole x)).1=w.D^2/w.r*(vel w.level.make p).1 at hd
  rw [ho] at hd
  change Flank.groove _ _ = x^2*(vel (v.F t) _).1 at he₁
  rw [hd,←mul_assoc] at he₁
  have ha := mul_pos (sq_pos_of_ne_zero hx) hf
  refine ⟨ho,?_,?_⟩
  · intro hh
    rw [he₁] at hh
    change Flank.groove w.level y=0
    rw [he₂,(mul_eq_zero.mp hh).resolve_left ha.ne',mul_zero]
  intro hh
  rw [he₁] at hh
  change 0<Flank.groove w.level y
  rw [he₂]
  exact mul_pos (sq_pos_of_ne_zero hy) (pos_of_mul_pos_right hh ha.le)

theorem Base.tested (h : v.Base) (hk : t^2<v.width) (hw : v.NearEdge t z)
    (hu : s∈Icc 0 (v.window t z)) :
    Channel (v.line t z s) (v.endA s) (v.testZ z s) ∧
    (v.tuck t z s).lift v.M=post (v.line t z s) 1 ∧
    (v.tuck t z s).lift (v.pole v.a)=post (v.line t z s) (v.endA s) := by
  have hs := hw.room h hu
  have ha := zero_lt_one.trans h.right
  have hz := h.left.trans hw.1
  have ha' := hs.bend_a h
  have hz' : 0<v.testZ z s := div_pos hz hs.low
  have hv (x : ℝ) (he : v.beam z (v.pole x)=0) :
      vel (v.tuck t z s).bend (v.pole x)=vel (v.F t) (v.pole x) := by
    rw [h.perturb hs,he,mul_zero,zero_smul,add_zero]
  have hb := h.not_beam hz
  have hm := h.test (t:=t) hs one_ne_zero one_ne_zero
    (by rw [h.perturb hs,←M,sub_self,smul_zero,add_zero])
    (by simp [Tuck.height,tuck,pole,gain])
  have hn := h.test hs ha.ne' (zero_lt_one.trans ha').ne' (hv v.a hb.1)
    (by simp [Tuck.height,tuck,pole,endA,gain,high];field_simp;ring)
  have hy := h.test hs (neg_ne_zero.mpr hz.ne') (neg_ne_zero.mpr hz'.ne') (hv (-z) hb.2)
    (by simp [Tuck.height,tuck,pole,testZ,gain,low];field_simp;ring)
  refine ⟨⟨h.unit,hs.bend_q,hs.bend_angular hk,hs.bend_polar h hu.1,ha',hz',
    hm.2.1 (by rw [h.groove];simp),hn.2.1 (by rw [h.groove];simp),hy.2.2 ?_⟩,hm.1,hn.1⟩
  rw [h.groove]
  exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (neg_neg_of_pos h.pos) (by linarith only [hz])) (by linarith only [hz,ha]))
    (by linarith only [hw.1])) (by linarith only [hw.2.1])
end Chambers.Flank.Well
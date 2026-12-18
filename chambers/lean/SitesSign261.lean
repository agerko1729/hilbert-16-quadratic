import SitesTrace261
import SitesJet261

/-! Each pair of prescribed nonzero roots reverses the sign at
the origin. At saturation this determines the sign of the trace. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.RootsChart
variable {X : Type} {f : X × ℝ → ℝ} {a b : ℕ → X → ℝ} {x : X} {m : ℕ}

theorem cut_mul {c : X → ℝ} {r : ℝ} (he : f (x,c x)=0) :
    f (x,r) = (r - c x)*cut f c (x,r) := by
  by_cases hn : r=c x
  · simp [hn,he]
  rw [cut,dslope_of_ne _ hn,slope_def_field,he,sub_zero,mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]

theorem Paired.factor (h : Paired m f a b x) (he : equations m f a b x=0)
    {k : ℕ} (hk : k < m) (r : ℝ) :
    rem f a b k (x,r) = (r-a k x)*(r-b k x)*rem f a b (k+1) (x,r) := by
  have hka := h.positive k hk
  have hkb := h.negative k hk
  have hi := h.all.mp he
  have ha : rem f a b k (x,a k x)=0 := congrFun he ⟨k,hk⟩
  have hb : rem f a b k (x,b k x)=0 :=
    (h.kept hk.le (fun j hj => hi _ (hj.trans hk))
      (fun j hj => ⟨(hkb.trans (h.positive j (hj.trans hk))).ne,
        (h.descending j k hj hk).ne⟩)).mpr (h.companion k hk (hi k hk))
  have hc : cut (rem f a b k) (a k) (x,b k x)=0 :=
    (cut_zero (z:=(x,b k x)) ha (hkb.trans hka).ne).mpr hb
  rw [cut_mul (r:=r) ha,cut_mul (r:=r) hc,rem,mul_assoc]

theorem Paired.switch (h : Paired m f a b x) (he : equations m f a b x=0)
    {k : ℕ} (hk : k ≤ m) {s : ℝ} (hs : 0 < rem f a b k (x,0) * Hopf.flip s k) :
    0 < f (x,0) * s := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    have hl : k < m := hk
    apply ih hl.le
    rw [h.factor he hl]
    have hp := mul_pos (mul_pos (h.positive _ hl) (neg_pos.mpr (h.negative _ hl))) hs
    rw [Hopf.flip] at hp
    convert hp using 1; ring

end Chambers.RootsChart
namespace Chambers.Hopf
open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half)
open RootsChart
variable {f : Coeff} {p : Plane} {m : ℕ} {s : ℝ} {H : Signed (field f) p}

theorem chart_sign (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p (2*m)) (hs : 0 < P.c*flip s m) :
    ∀ᶠ z : Charts m in 𝓝 ((f,p),0), z.2 ∈ ordered m → chart B m z=0 →
      0 < tr (guide z.1).1 (guide z.1).2 * s := by
  let g := fun z : Charts m => rem (front H m) (site m) (partner B m) m (z,0) * flip s m
  have hg : ContinuousAt g ((f,p),0) :=
    (((chain B h he m).smooth_rem le_rfl 1).continuousAt.comp
      (f:=fun z : Charts m => (z,0)) (continuousAt_id.prodMk continuousAt_const)).mul continuousAt_const
  have hp : 0 < g ((f,p),0) := by
    dsimp only [g]
    rw [rem_base B h he P,div_mul_eq_mul_div,mul_assoc]
    exact div_pos (mul_pos h.Tpos hs) P.pos
  have ht : Tendsto (fun z : Charts m => guide z.1) (𝓝 ((f,p),0)) (𝓝 (f,p)) := by
    have ha := (guide_smooth.continuous.comp (continuous_fst (Y:=Sites m))).tendsto ((f,p),0)
    simpa [Function.comp_def,guide_self (w:=(f,p)) he] using ha
  filter_upwards [hg.eventually_const_lt hp,chart_near B h he m,ht.eventually (gap_zero H h)]
    with z hz hs ht ho heq
  have hpos := (hs ho).switch heq le_rfl hz
  change 0 < Signed.gap H (rad (guide z.1))*s at hpos
  obtain ⟨hT,hg⟩ := ht (guide_zero _)
  rw [hg,mul_pos_iff] at hpos
  rcases hpos with ⟨hg,hs⟩ | ⟨hg,hs⟩
  · have hh := Real.one_lt_exp_iff.mp (sub_pos.mp hg)
    have hp := pos_of_mul_pos_left hh hT.le
    exact mul_pos (by linarith) hs
  have hh := Real.exp_lt_one_iff.mp (sub_neg.mp hg)
  have hp := neg_of_mul_neg_left hh hT.le
  exact mul_pos_of_neg_of_neg (by linarith) hs

end Chambers.Hopf

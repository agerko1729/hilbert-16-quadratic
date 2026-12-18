import ShiftOne261
import DuplexPath261

/-! First companion trace wall. A single nest with a less
unstable empty source reaches the dual-wall comparison. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {i e t b : ℝ}

def ride (a : Pair) (i e : ℝ) : TraceWall.S := (a.form e,(i,0),(-i,0))

theorem RailData.trace (h : a.RailData) (hi : i^2=1)
    (ha : 0≤tr (a.form t) (i,0)) (hb : 0≤b*tr (a.form t) (-i,0)) (hc : b≠0)
    (ht : TraceWall.Fair (a.form t)) : a.ride i t∈TraceWall.locus 1 b := by
  have hj : (-i)^2=1 := by rwa [neg_sq]
  change TraceWall.Wall (a.form t) (i,0) (-i,0) 1 b
  refine ⟨h.simple _,(h.inf _).1,ht,
    ⟨a.root hi,by simpa using ha,a.regular_axis h.good hi,one_ne_zero⟩,
    ⟨a.root hj,hb,a.regular_axis h.good hj,hc⟩,?_,fun _ hh => h.two hi hh.1 hh.2.1⟩
  intro he
  have hz : i= -i := congrArg Prod.fst he
  rw [show i=0 by linarith only [hz]] at hi;norm_num at hi

def Solid (a : Pair) (e i : ℝ) := ∀ t, a.precedes i t e → a.form t∈U

theorem Rider.glides (h : a.Rider e i) (he : a.Solid e i)
    (ht : t<e) (hb : 0<b*tr (a.form e) (-i,0))
    (hu : a.ride i t∈TraceWall.locus 1 b) :
    JoinedIn (TraceWall.locus 1 b) (a.ride i e) (a.ride i t) := by
  let F := fun s => a.ride i (Binest.Simul.mix e t s)
  have hc : Continuous F :=
    (a.cont.comp (Binest.Simul.blending _ _)).prodMk continuous_const
  apply JoinedIn.ofLine hc.continuousOn (by simp [F,Binest.Simul.start]) (by simp [F,Binest.Simul.finish])
  rintro _ ⟨s,hs,rfl⟩
  unfold F
  let k := Binest.Simul.mix e t s
  change a.ride i k ∈ TraceWall.locus 1 b
  have hk : t≤k := by
    unfold k Binest.Simul.mix
    linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.le)]
  have hk' : k≤e := by
    unfold k Binest.Simul.mix
    linarith only [mul_nonneg hs.1 (sub_nonneg.mpr ht.le)]
  rcases hk.eq_or_lt with heq|hk
  · rw [←heq];exact hu
  have ha : 0<tr (a.form k) (i,0) := by
    have hh : 0≤1*tr (a.form t) (i,0) := hu.first.sign
    rw [a.rate] at hh ⊢
    linarith only [hh,hk]
  have hd : 0<b*tr (a.form k) (-i,0) := by
    have hh : 0≤b*tr (a.form t) (-i,0) := hu.other.sign
    rw [a.rate] at hh hb ⊢
    rcases lt_or_ge 0 b with h'|h'
    · linarith only [hh,mul_pos h' (sub_pos.mpr hk)]
    linarith only [hb,mul_nonpos_of_nonpos_of_nonneg h' (sub_nonneg.mpr hk')]
  apply h.toRailData.trace h.sign ha.le hd.le (left_ne_zero_of_mul hb.ne')
  apply TraceWall.fair_of_mem
  rcases hk'.eq_or_lt with hh|hh
  · rw [hh];exact h.regular
  apply he k
  refine ⟨hh,ha,?_⟩
  exact pos_of_mul_pos_right
    (show 0<b^2*(tr (a.form k) (-i,0)*tr (a.form e) (-i,0)) by linarith only [mul_pos hd hb]) (sq_nonneg _)

theorem Rider.follower (h : a.Rider e 1) (he : a.Solid e 1) (hb : 0<a.β) (ht : a.β<e) :
    ∃ w, Duplex.Charted (a.form e) (1,0) (-1,0) 1 1 w := by
  have ha : 0<tr (a.form a.β) (1,0) := by rw [a.rate];linarith only [hb]
  have hc : tr (a.form a.β) (-1,0)=0 := by rw [a.rate];ring
  have h₁ := h.showUp ht ha.le
  have h₂ : Tests.At (a.form a.β) (-1,0) :=
    ⟨a.root (by norm_num),a.regular_axis h.good (by norm_num),.inl ((field_trace _ _).trans hc)⟩
  obtain ⟨hi,hl⟩ := h.toRailData.inf a.β
  obtain ⟨w,hw⟩ := Duplex.charted h₁ h₂ (by norm_num) hi hl (mul_pos zero_lt_one ha) hc
    (by rw [a.hand];linarith only [h.good.2.1]) one_ne_zero
  have hp := h.glides he ht (by rw [a.rate];linarith only [ht]) hw.journey.source_mem
  exact ⟨w,hw.wall,by simpa [angularTag,form] using hw.angle,hp.trans hw.journey⟩
end Chambers.Twin.Pair
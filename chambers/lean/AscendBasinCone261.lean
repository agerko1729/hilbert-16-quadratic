import AscendBasinMoment261
import AscendBasinFar261

/-! Simultaneous directions for a strong neutral return
and either side of a collision of affine equilibria. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles One.Stable Motion Confinement
open Variation (κ)
variable {p : Params} {a : Base → Plane} {x v : ℝ}

theorem Area.Y (h : Area p) : Ascend.Y p=Joint.pure p := by
  have ht : 2*p.q-1≤0 := by linarith only [h.high]
  simp [Ascend.Y,Joint.pure,max_eq_right ht]

theorem pushE (hp : Area p) (hq : 0<p.q) (hs : AnalyticAt ℝ a (base p))
    (hc : Cross p (a (base p)) x) (hd : col (gapD p a) rad (x,base p)=0) :
    0<col (gapD p a) shear (x,base p) := by
  have hh := (regular_ray (fit_reg p).contDiffAt.analyticAt hs hc.ray hc.zero).1.differentiableAt
  rw [←radial (D:=gapD p a) hh] at hd
  change deriv (Confinement.delta p.field (a (base p))) x=0 at hd
  rw [delta_eq hc.ray hc.zero] at hd
  let g : Drive := ⟨0,1,0⟩
  let b (t : ℝ) := (glide shear ((x,base p),t)).2
  have hb : b 0=base p := by simp [b]
  have hb' : AnalyticAt ℝ b 0 := by
    apply ContDiffAt.analyticAt
    unfold b glide
    fun_prop
  let m := a ∘ b
  have hm : m 0=a (base p) := by simp [m,hb]
  have hr : AnalyticAt ℝ m 0 := by rw [←hb] at hs;exact hs.comp hb'
  have hshift (t : ℝ) : g.shift p t=fit p (b t) := by
    simp [g,Drive.shift,base,b,glide,shear,fit]
  have hg : Cross (g.shift p 0) (m 0) x := by simpa [hm]
  have he : deriv (rayReturn (g.shift p 0).field (m 0)) x=1 := by
    rw [Drive.zero,hm];exact sub_eq_zero.mp hd
  have hv := g.increases (p:=p) hr ⟨hp.pos,hq⟩ (by simp [Drive.eval,g]) hg he
  rw [←glide_D (D:=gapD p a) shear hh]
  have eq : (fun t => gapD p a (glide shear ((x,base p),t)))=(fun t => g.gap p m (t,x)) := by
    funext t
    rw [Drive.gap,hshift]
    change Confinement.delta (fit p (b t)).field (m t) (x+t*0)=_
    simp
  rwa [eq]

def signed (i : Bool) (z : ℝ) := if i then 0<z else z<0

theorem cone (hp : Area p) (c : Crash p v) (hs : AnalyticAt ℝ a (base p))
    (hc : Cross p (a (base p)) x) (ht : p.field.trace (a (base p))<0)
    (hd : deriv (Confinement.delta p.field (a (base p))) x=0) (i : Bool) :
    let D := gapD p a
    let w := (x,base p)
    ∃ y : Point, y.2.1<0 ∧ signed i (speed p v y.2*col D bias w-v^2*col D y w) ∧
      (Q D w rad rad=0 → Joint.diffAt p D y x<0) := by
  let D := gapD p a
  let w := Joint.loc p x
  have h := hp.mode hc ht hd.le
  have hf := h.resolve_right (fun e => c.positive.not_ge e.2.2.1.le)
  obtain ⟨hD,hr,hb,hi⟩ := action h rfl hs hc ht hd
  have hh : 0<κ p := by
    apply div_pos _ hp.pos
    have hh := hf.2.2.1
    simpa only [zero_mul] using (lt_div_iff₀ (add_pos zero_lt_one hp.pos)).mp hh
  have hu : D w=0 := sub_eq_zero.mpr hc.fix
  obtain ⟨g⟩ := Joint.raw (p:=p) hs hc.pos hc.zero hc.ray hu
  have hb' : 0<col D bias w := hb
  cases i
  · obtain ⟨m,hm⟩ := g.regular hp.range
    have hu := hp.slow c hm hh hb' rfl hu hr
    refine ⟨Joint.pure p,hp.decrease,sub_neg.mpr hu,?_⟩
    rw [hp.Y] at hi
    exact hi
  by_cases h₂ : Q D w rad rad=0
  · have ha : (a (base p)).2≠p.A := by
      have hv := (axis_zero hp hc.zero).2.2.2.2
      intro h'
      rw [h',Params.h,sub_self,zero_mul,zero_div] at hv
      exact ht.ne hv
    have hq : ChamberClock.admissible p := ⟨hp.pos,⟨c.positive,hp.right⟩,hf.2.2.1.ne'⟩
    obtain ⟨b⟩ := g.bundle hq hp.decrease.ne ha
    have hS : Restoration.slice (D ∘ Joint.chart p) 0=Confinement.delta p.field (a (base p)) := by
      funext t
      change gapD p a (Joint.chart p (t,0))=_
      rw [Joint.chart_zero,Joint.loc,gapD,original]
    have hv : iteratedDeriv 2 (Confinement.delta p.field (a (base p))) x=0 := by
      change iteratedDeriv 2 (fun t => D (t,base p)) x=0
      exact (radial_two hD).trans h₂
    obtain ⟨M,hM,hm,hQ⟩ := b.sink_moments hD (hS.symm ▸ hd) (hS.symm ▸ hv) hq hf hh
    refine ⟨Joint.pivot p M,?_,?_,fun _ => ?_⟩
    · simpa [Joint.pivot,Joint.pure,bias,shear] using hp.decrease
    · change 0<speed p v _*col D bias w-v^2*col (gapD p a) _ (Joint.loc p x)
      rw [hm,mul_zero,sub_zero,hp.fast c]
      exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos c.low) hh) (add_pos (hp.part c).1 (mul_pos hM c.low))) hb'
    unfold Joint.diffAt
    rw [hm,zero_mul,sub_zero]
    exact mul_neg_of_neg_of_pos hQ hb'
  let Y := Joint.pure p
  let A := speed p v Y.2*col D bias w-v^2*col D Y w
  let B := v^3*col D bias w+v^2*col D shear w
  have he : 0<col D shear w := pushE hp c.positive hs hc hr
  have hB : 0<B := add_pos (mul_pos (pow_pos c.low 3) hb') (mul_pos (sq_pos_of_pos c.low) he)
  let r := (A-1)/B
  refine ⟨Y+r • shear,by simpa [Y,shear,Joint.pure] using hp.decrease,?_,fun hh => (h₂ hh).elim⟩
  change 0<speed p v (Y+r • shear).2*col D bias w-v^2*col D (Y+r • shear) w
  rw [speed_line,speed_shear]
  have hx : r*B=A-1 := div_mul_cancel₀ _ hB.ne'
  simp only [B,A,col,map_add,map_smul,smul_eq_mul] at hx ⊢
  linarith only [hx]

end Chambers.Ascend.Basin

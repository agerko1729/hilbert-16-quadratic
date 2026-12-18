import AscendShelfPrepare261

/-! At a neutral return the compensated tilt has strictly
    positive response when the first focal quantity is negative. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles One.Stable Motion Confinement
variable {p : Params} {a : Base → Plane} {x : ℝ}

def beamTilt : Point := (0,0,1,0)

theorem positive_beamTilt (hp : LargerSide p) (hs : AnalyticAt ℝ a (base p))
    (hc : Cross p (a (base p)) x) (hh : DifferentiableAt ℝ (gapD p a) (x,base p))
    (hd : col (gapD p a) rad (x,base p)=0) : 0<col (gapD p a) beamTilt (x,base p) := by
  rw [←radial hh] at hd
  change deriv (Confinement.delta p.field (a (base p))) x=0 at hd
  rw [delta_eq hc.ray hc.zero] at hd
  let g : Drive := ⟨0,1,0⟩
  let b (t : ℝ) := (glide beamTilt ((x,base p),t)).2
  have hb : b 0=base p := by simp [b]
  have hb' : AnalyticAt ℝ b 0 := by
    apply ContDiffAt.analyticAt
    unfold b glide
    fun_prop
  let m := a ∘ b
  have hm : m 0=(a (base p)) := by simp [m,hb]
  have hr : AnalyticAt ℝ m 0 := by rw [←hb] at hs;exact hs.comp hb'
  have hshift (t : ℝ) : g.shift p t=fit p (b t) := by
    simp [g,Drive.shift,base,b,glide,beamTilt,fit]
  have hg : Cross (g.shift p 0) (m 0) x := by simpa [hm]
  have he : deriv (rayReturn (g.shift p 0).field (m 0)) x=1 := by
    rw [Drive.zero,hm];exact sub_eq_zero.mp hd
  have hv := g.increases (p:=p) hr ⟨hp.pos,hp.left⟩ (by simp [Drive.eval,g]) hg he
  rw [←glide_D beamTilt hh]
  have eq : (fun t => gapD p a (glide beamTilt ((x,base p),t)))=(fun t => g.gap p m (t,x)) := by
    funext t
    rw [Drive.gap,hshift]
    change Confinement.delta (fit p (b t)).field (m t) (x+t*0)=_
    simp
  rwa [eq]


end Chambers.Ascend.Joint

namespace Chambers.Ascend.Shelf
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {x : U} {v : Site} {r : ℝ}

def balance (p : FourCycles.Params) : ℝ := grade p/((1+p.A)*scale p p.A*p.A)

theorem cancel_balance {p : FourCycles.Params} (h : LargerSide p) :
    balance p*scale p p.A*p.A=grade p/(1+p.A) := by
  have := h.pos
  have := scale_pos p p.A
  unfold balance
  field_simp

theorem negative_balance {p : FourCycles.Params} (h : LargerSide p) (hg : grade p<0) :
    balance p<0 := by
  have := h.pos
  have := scale_pos p p.A
  exact div_neg_of_neg_of_pos hg (by positivity)

theorem balanced_release (h : Approach x v) (hr : Cross h.chart h.src r)
    (h₁ : Hopf.first (model h.chart) h.src<0) (hn : ¬Pulse v) :
    ∀ᶠ b in 𝓝 (balance h.chart), ∀ᶠ z in 𝓝 ((v,r),(0:ℝ)), 0<z.2 → frontD z.1=0 →
      Focused (form (glide h.chart.direction.A b z.1.1 z.2)) → Pulse (glide h.chart.direction.A b z.1.1 z.2) := by
  let p := h.chart
  let a := fun z => vertex (fit p z)
  let D := gapD p a
  let u := Joint.loc p r
  have hs : AnalyticAt ℝ a (base p) := by
    apply ContDiffAt.analyticAt
    simp only [a,vertex,fit,FourCycles.Params.t];fun_prop
  have h₀ : D u=0 := sub_eq_zero.mpr hr.fix
  obtain ⟨w⟩ := Joint.raw hs h.range.pos hr.zero hr.ray h₀
  obtain ⟨m,hm⟩ := w.regular h.range.hp
  have hd : DifferentiableAt ℝ D u := w.disp.differentiableAt
  have hf : Motion.col D rad u=0 := by
    rw [show u=(r,base p) from rfl,←radial hd]
    exact fold h hr h₁ hn
  have hx := hm.unforced h₀ hf h.range ((height_eq h.range.hp).trans h.height) rfl
  have hb := Joint.positive_beamTilt h.range hs hr hd hf
  let y (b : ℝ) : Point := (0,velocity p 1 b)
  have he : balance p*scale p p.A*p.A=grade p/(1+p.A) := cancel_balance h.range
  have hy : y (balance p)=Joint.pivot p 0-(balance p*scale p p.A) • Joint.beamTilt := by
    ext <;> simp [y,velocity,rate,Joint.pivot,Joint.pure,bias,Joint.beamTilt,Bautin.Sky.Press.V,he]
  have ho : 0<Motion.col D (y (balance p)) u := by
    have hg := mul_neg_of_neg_of_pos (negative_balance h.range ((grade_neg h.focused).mpr h₁)) (scale_pos p p.A)
    unfold Motion.col at hb hx ⊢
    rw [hy,map_sub,map_smul,smul_eq_mul,hx]
    exact sub_pos.mpr (mul_neg_of_neg_of_pos hg hb)
  have hc : Continuous (fun b => Motion.col D (y b) u) := by unfold Motion.col y velocity;fun_prop
  filter_upwards [hc.continuousAt.eventually_mem (Ioi_mem_nhds ho)] with b hb
  let g := fun z : (Site × ℝ) × ℝ => slide p.direction.A b z.1 z.2
  have hreg : AnalyticAt ℝ g ((v,r),0) := slide_reg h _ _
  have he : g ((v,r),0)=(v,r) := slide_same _ _ _
  have hg := front_reg h.range hr
  rw [←he] at hg
  have hD := hg.comp hreg
  let f := fun t => (r,base (form (glide p.direction.A b v t)))
  have h₀ : f 0=u := by simp [f,u,p,Joint.loc,Approach.chart]
  have ht : HasDerivAt f (y b) 0 := by
    have hh := rates h.range h.focused h.room_pos 1 b
    rw [one_mul] at hh
    exact (hasDerivAt_const 0 _).prodMk hh
  have hd' : HasDerivAt (D ∘ f) (Motion.col D (y b) u) 0 := by
    rw [←h₀] at hd ⊢
    exact hd.hasFDerivAt.comp_hasDerivAt 0 ht
  have hy : 0<deriv (fun t => (frontD ∘ g) ((v,r),t)) 0 := by
    change 0<deriv (D ∘ f) 0
    rwa [hd'.deriv]
  have hh := contact h hr h₁
  rw [←he] at hh
  filter_upwards [strict_step hD hy,hreg.continuousAt.eventually hh] with z hz hc ht he hw
  apply hc hw
  simpa only [Function.comp_apply,g,slide_same,he] using hz ht

variable {S : Set Site}
theorem balanced (h : Approach x v) (hv : v∈closure S) (hG : ∀ w∈S,GoodPair x w)
    (h₁ : grade h.chart<0) : ∀ᶠ b in 𝓝 (balance h.chart),Prepared S v h.chart.direction.A b := by
  by_cases hp : Pulse v
  · exact Eventually.of_forall (fun _ => persistent h hv hp _ _)
  have hn := (grade_neg h.focused).mp h₁
  obtain ⟨r,hr,hh⟩ := h.caught hv hG hn hp
  filter_upwards [balanced_release h hr hn hp] with b hb
  refine ⟨r,_,hh,fun _ h => h.1,?_⟩
  filter_upwards [hb] with z hz hK ht
  apply hz ht
  rcases hK with he|he
  · rw [he];exact sub_eq_zero.mpr hr.fix
  exact he.2

end Chambers.Ascend.Shelf

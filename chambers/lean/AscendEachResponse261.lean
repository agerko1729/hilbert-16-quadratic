import AscendEachLaunch261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

variable {d : Base}
def coast (b : ℝ) : Base := (0,1,-b)

theorem move_down (h : Alert x p) {b : ℝ} (hb : 0<b) (ht : 0<p.R p.A ∨ b<p.A) :
    Down p (coast b) := by
  have hv := Shelf.advance h.close.side (zero_lt_one.trans h.room)
  refine ⟨le_rfl,?_,by simp [effect,coast],ht.imp_right (fun hi=>by simp [buoy,coast,hi])⟩
  simpa [Gain,coast] using And.intro hv (mul_pos hv hb)

theorem choose (h : Alert x p) (ht : 0<p.R p.A) (k : Mark p a)
    (hr : unitAt p (a (base p)) r) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∃d, Down p d ∧ σ*col (gapD p a) (0,d) (r,base p)<0 := by
  let Z := gapD p a
  let w := (r,base p)
  let E := col Z Joint.beamTilt w
  let J := col Z bias w
  have hd := (k.reg hr.1).differentiableAt
  have hz : col Z rad w=0 := by rw [show w=(r,base p) from rfl,←radial hd]; exact hr.2
  have hp : 0<E := Joint.positive_beamTilt h.close.side k.smooth hr.1 hd hz
  have hj : 0<J := Joint.positive_bias h.close.side k.smooth hr.1 hd hz
  have eq (b : ℝ) : col Z (0,coast b) w=E-b*J := by
    rw [show (0,coast b)=Joint.beamTilt-b • bias by ext <;> simp [coast,Joint.beamTilt,bias]]
    simp [col,E,J]
  rcases hσ with rfl|rfl
  · refine ⟨coast (2*E/J),move_down h (by positivity) (.inl ht),?_⟩
    rw [one_mul,eq,div_mul_cancel₀ _ hj.ne'];linarith only [hp]
  refine ⟨coast ((E/2)/J),move_down h (by positivity) (.inl ht),?_⟩
  rw [neg_one_mul,eq,div_mul_cancel₀ _ hj.ne'];linarith only [hp]

def guidePoint (z : (Base × (Base × ℝ)) × ℝ) : Point := (z.2,L z.1.1 z.1.2)

theorem response {G : Point → ℝ} (h : AnalyticAt ℝ G (r,base p))
    (hd : col G (0,d) (r,base p)<0) :
    ∀ᶠ z in 𝓝 ((d,(base p,(0:ℝ))),r),0<z.1.2.2 → G (guidePoint z)<G (z.2,z.1.2.1) := by
  let F := fun w : (Point × Base) × ℝ => (w.1.1.1,L w.1.2 (w.1.1.2,w.2))
  let u := ((r,base p),d)
  have h₀ : F (u,0)=(r,base p) := by simp [F,u]
  have hf : AnalyticAt ℝ F (u,0) := by apply ContDiffAt.analyticAt; unfold F L;fun_prop
  have hg : AnalyticAt ℝ (-G ∘ F) (u,0) := by rw [←h₀] at h;exact h.neg.comp hf
  have hv : HasDerivAt (fun t=>F (u,t)) (0,d) 0 := (hasDerivAt_const 0 r).prodMk (L_rate _ _ 0)
  have he := h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv h₀.symm
  have hh : 0<deriv (fun t=>(-G ∘ F) (u,t)) 0 := he.fun_neg.deriv.trans_gt (neg_pos.mpr hd)
  have hc : ContinuousAt (fun z : (Base × (Base × ℝ)) × ℝ=>(((z.2,z.1.2.1),z.1.1),z.1.2.2))
      ((d,(base p,0)),r) := by fun_prop
  filter_upwards [hc.eventually (strict_step hg hh)] with z hz ht
  simpa [F,guidePoint] using hz ht

def Guard (p : Params) (a : Base → Plane) (r : ℝ) (K : Set Base) (d : Base) :=
    ∀ᶠ z in 𝓝 ((d,(base p,(0:ℝ))),r), z.1.2.1∈K → 0<z.1.2.2 →
      ¬unitAt (fit p (L z.1.1 z.1.2)) (a (L z.1.1 z.1.2)) z.2

theorem Mark.tilt (k : Mark p a) {K : Set Base}
    (h : ∀r,(r=0 ∧ p.field.trace (a (base p))=0) ∨ unitAt p (a (base p)) r → Guard p a r K d) :
    ∀ᶠe in 𝓝 d,Shield p K e := by
  let f := fun z : Base × (Base × ℝ)=>L z.1 z.2
  have hc : Continuous f := by unfold f L;fun_prop
  have hf : Tendsto f (𝓝 (d,(base p,0))) (𝓝 (base p)) := by simpa only [f,L₀] using hc.tendsto (d,(base p,0))
  have hh := k.guard (P:=fun z=>z.2.1∈K ∧ 0<z.2.2) hf (fun r hr=>(h r hr).mono fun _ hw hz=>hw hz.1 hz.2)
  obtain ⟨H,hH,V,hV,hU⟩ := mem_nhds_prod_iff.mp hh
  filter_upwards [hH] with e he
  filter_upwards [hV] with w hw h₁ h₂
  exact hU (show (e,w)∈H ×ˢ V from ⟨he,hw⟩) ⟨h₁,h₂⟩

theorem ordinary {σ : ℝ} (k : Mark p a) (h : unitAt p (a (base p)) r)
    (hs : ∀ᶠ w in 𝓝 (r,base p),Strong (fit p w.2) → σ*gapD p a w<0)
    (hd : σ*col (gapD p a) (0,d) (r,base p)<0) : Guard p a r (slice x p) d := by
  let G := fun w=>σ*gapD p a w
  have hb := k.reg h.1
  have hv : col G (0,d) (r,base p)<0 := by
    rw [col,(hb.differentiableAt.hasFDerivAt.const_mul σ).fderiv]; exact hd
  have hc : ContinuousAt (fun z : (Base × (Base × ℝ)) × ℝ=>(z.2,z.1.2.1)) ((d,(base p,0)),r) := by fun_prop
  filter_upwards [response (G:=G) (analyticAt_const.mul hb) hv,hc.eventually hs] with z hz hw hh ht hn
  have he : gapD p a (guidePoint z)=0 := sub_eq_zero.mpr hn.1.fix
  have hx := (hz ht).trans (hw hh.1)
  simp only [G,he,mul_zero,lt_self_iff_false] at hx

end Chambers.Ascend.Duets.OneEach

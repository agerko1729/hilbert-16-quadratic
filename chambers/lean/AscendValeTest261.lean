import AscendValePosts261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles Confinement
open Shelf (grade)
variable {a : Patch → Plane} {d : Base}
def fixed (a : Patch → Plane) (p : Params) (z : Base) := a (angle p,z)
def flow (d : Base) (z : (ℝ × Patch) × ℝ) := (z.1.1,forward d z.1.2 z.2)

theorem fixed_reg (ha : Pin p m a) : AnalyticAt ℝ (fixed a p) (base p) := by
  have ht : AnalyticAt ℝ (fun z : Base => (angle p,z)) (base p) := analyticAt_const.prod analyticAt_id
  exact ha.smooth.comp_of_eq ht rfl

theorem echo_step (h : Mark p) (ha : Pin p (vertex p) a) (hr : Cross p (vertex p) r)
    (ht : Tangent p d) (hd : col (gapD p (fixed a p)) (0,d) (r,base p)<0) :
    ∀ᶠ z in 𝓝 ((r,code p),(0:ℝ)),0<z.2 → echo a (flow d z)<echo a z.1 := by
  let G := echo a ∘ flow d
  have hc : AnalyticAt ℝ (flow d) ((r,code p),0) := by
    have hi : AnalyticAt ℝ (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((r,code p),0) :=
      (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
    exact (analyticAt_fst.comp analyticAt_fst).prod ((forward_reg d (code p,0)).comp_of_eq hi rfl)
  have ho : flow d ((r,code p),0)=(r,code p) := by simp [flow]
  have hh : AnalyticAt ℝ G ((r,code p),0) :=
    (echoes h.toArea.toIndex ha h.zero hr.ray).1.comp_of_eq hc ho
  have ha' : fixed a p (base p)=vertex p := ha.point
  have hv : Cross p (fixed a p (base p)) r := ha'.symm ▸ hr
  have hD : DifferentiableAt ℝ (gapD p (fixed a p)) (r,base p) :=
    (regular_ray (fit_reg p).contDiffAt.analyticAt (fixed_reg ha) hv.ray hv.zero).1.differentiableAt
  have hw := (hasDerivAt_const (0:ℝ) r).prodMk (travel ht)
  have hu : HasDerivAt (fun t => G ((r,code p),t)) (col (gapD p (fixed a p)) (0,d) (r,base p)) 0 :=
    hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw (by rw [stay])
  have hl : signed false (deriv (fun t => G ((r,code p),t)) 0) := by rw [hu.deriv];exact hd
  filter_upwards [signed_step hh hl] with z hz hs
  simpa only [G,Function.comp_apply,flow,start] using sub_neg.mp (hz hs)

theorem echo_fold (h : Mark p) (ha : Pin p (vertex p) a) (hr : Cross p (vertex p) r)
    (hg : 0<grade p) (hz : deriv (δ p (vertex p)) r=0) {i : ℝ} (hi : 0 ≤ i) :
    ∀ᶠ z in 𝓝 ((r,code p),(0:ℝ)),0<z.2 → echo a (flow (-wind p i) z)<echo a z.1 := by
  have he : fixed a p (base p)=vertex p := ha.point
  have hv : Cross p (fixed a p (base p)) r := he.symm ▸ hr
  have hD : DifferentiableAt ℝ (gapD p (fixed a p)) (r,base p) :=
    (regular_ray (fit_reg p).contDiffAt.analyticAt (fixed_reg ha) hv.ray hv.zero).1.differentiableAt
  have hd : col (gapD p (fixed a p)) rad (r,base p)=0 := by
    rw [←radial hD]
    change deriv (δ p (fixed a p (base p))) r=0
    rwa [he]
  apply echo_step h ha hr (tangent h i).neg
  have hu := win_neutral h (fixed_reg ha) hv hd hi hg
  rw [show ((0:ℝ),-wind p i)= -(0,wind p i) by simp,col,map_neg]
  exact neg_neg_of_pos hu

end Chambers.Ascend.Basin.Vale

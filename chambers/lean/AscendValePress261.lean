import AscendValeMold261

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

open Shelf (grade)
open Focused (strength)
theorem mold_marks (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0) :
    ∀ᶠ z in 𝓝 (0:Base), 0≤z.2.1 → 0≤z.2.2 →
      let u:=form (mold p z)
      Mark u ∧ grade u=z.2.2 ∧ strength u=strength p+(1+2*p.q)*z.2.1 := by
  have hm := mold_reg h.toArea.toIndex (lip h hz)
  have hc := crest_near h hz
  rw [←mold_base h hz] at hc
  have hk : ContinuousAt (fun z : Base => p.q*(p.A+z.2.1)-p.k) 0 := by fun_prop
  have hn : p.q*(p.A+(0:Base).2.1)-p.k≠0 := by simpa using (lip h hz).ne
  filter_upwards [hm.continuousAt.eventually hc,hk.eventually_ne hn] with z hs hn ha hb
  have he : strength (form (mold p z))=strength p+(1+2*p.q)*z.2.1 := by
    change (1+2*p.q)*(1+(p.A+z.2.1))=_;unfold strength;ring
  have hv := mold_grade hn
  refine ⟨hs ⟨?_,hv.symm ▸ hb,he.symm ▸ h.strength.trans (le_add_of_nonneg_right (mul_nonneg h.bank.le ha))⟩,hv,he⟩
  unfold depth height mold form angle base ceiling Params.t;dsimp;ring

def cost (p : Params) := p.k*(1+p.A)^2/(p.k-p.q*p.A)
def premium (p : Params) (v : ℝ) := v^2*(p.A+v)*(cost p+v-1)
theorem cost_gt (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0) : 1<cost p := by
  have hi := lip h hz
  unfold cost
  rw [one_lt_div₀ (by linarith)]
  have hh := mul_pos (show 0<2-p.q by linarith only [h.right]) h.toArea.pos
  have hv := mul_pos h.k_pos (sq_pos_of_pos h.toArea.pos)
  unfold Params.k at hv ⊢
  linarith only [hh,hv]
theorem premium_pos (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0) {v : ℝ} (hv : 0<v) :
    0<premium p v := by
  unfold premium
  exact mul_pos (mul_pos (sq_pos_of_pos hv) (add_pos h.toArea.pos hv))
    (sub_pos.mpr ((cost_gt h hz).trans (lt_add_of_pos_right _ hv)))

theorem cost_E (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0) (s : ℝ) :
    (form (mold p (s,0,0))).e=p.e+s*(1-p.A-cost p) := by
  have he := congrArg (fun z : Patch=>z.2.2.1) (mold_base h hz)
  change (form (mold p (0,0,0))).e=p.e at he
  rw [←he]
  simp only [mold,form,sheet₀,Params.θ,Params.k,Params.t,cost,add_zero]
  rw [show 1-p.q-p.q*p.A= -(p.q*p.A-(1-p.q)) by ring,div_neg];ring

theorem mold_well (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0) (v s : ℝ) :
    well (form (mold p (s,0,0))) v=well p v+s*premium p v := by
  let u:=form (mold p (s,0,0))
  have ha : u.A=p.A := add_zero _
  have he : u.e=p.e+s*(1-p.A-cost p) := cost_E h hz s
  have hj : u.j=ceiling u u.A u.e := rfl
  change well u v=_
  unfold well premium FourCycles.Confinement.c₁ FourCycles.Confinement.c₂
  rw [hj,←h.ceiling]
  simp only [ceiling,ha,he,show u.q=p.q from rfl,show u.C=p.C+s from rfl,show u.t=p.t from rfl]
  ring

end Chambers.Ascend.Basin.Vale

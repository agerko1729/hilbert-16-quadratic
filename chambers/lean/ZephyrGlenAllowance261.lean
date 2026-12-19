import ZephyrGlenGrowth261
import AscendDuneBraidActive261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
open Bautin.Sky (bendK)
open Course (Lift)
theorem allowance (u:Flight p) (hp:Sun p) {b : ℝ} (hb : 0<b) :
    ∃ c d, 0<d ∧ ∀ v∈u.swept, d≤b*(1-v.1)+c*(bendK p 0 v) := by
  let f := fun z : ℝ × Base => b*(1-z.2.1)+z.1*(bendK p 0 z.2)
  have hc : Continuous f := by unfold f bendK;fun_prop
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v∈u.swept,v∈u.swept → 0<t → 0<f (t,v) := by
    apply u.swept_compact.eventually_forall_of_forall_eventually
    intro v hv
    rcases (u.swept_mem hv).2.lt_or_eq with hl|he
    · have hh : 0<f (0,v) := by simp [f,mul_pos hb (sub_pos.mpr hl)]
      exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds hh)).mono (fun _ h _ _ => h)
    have hk : 0<bendK p 0 v := by
      have hd:=u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg
      simp [bendK,he,u.swept_high hv he]
      linarith only [hd.1,hd.2.2.1]
    have hg : Continuous (fun z : ℝ × Base => bendK p 0 z.2) := by unfold bendK;fun_prop
    filter_upwards [hg.continuousAt.eventually_mem (Ioi_mem_nhds hk)] with z hz hv ht
    exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le (sub_nonneg.mpr (u.swept_mem hv).2)) (mul_pos ht hz)
  obtain ⟨c,hc',hv⟩ := (eventually_mem_nhdsWithin.and
    (h.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  have hm : Continuous (fun v => f (c,v)) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v,hv',hl⟩ := u.swept_compact.exists_isMinOn ⟨_,u.sheet_mem zero_lt_one⟩ hm.continuousOn
  exact ⟨c,f (c,v),hv _ hv' hv' hc',fun _ h => hl h⟩



theorem amplify {d:Ascend.Base} {u:Flight p} (l:Lift u) (h:Sun p) (ht:0<t)
    (hh:∀y,0<y→t≤l.act d y):∃v:Lift u,∃r>0,∀y,0<y → r*(1+y)≤v.act d y:=by
  obtain ⟨a,r,hr,hv⟩:=allowance u h ht
  refine ⟨l.edit a,r,hr,fun y hy=>?_⟩
  rw [l.adjust _ hy]
  have hc:=mul_le_mul_of_nonneg_right (hv _ (u.sheet_mem hy)) (add_pos zero_lt_one hy).le
  rw [show (u.sheet y).1=y/(1+y) from rfl] at hc
  field_simp at hc
  linarith only [hc,hh _ hy]

end Glen

end Zephyr
end Chambers.Ascend.Dune

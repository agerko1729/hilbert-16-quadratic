import AscendDuneNear261
import BautinBoundary261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Wing
open FourCycles (Params)
open FourCycles.Saddle (W height heightD left right left_spec right_spec)
open Bautin.Sky (Flight Mismatch)
open Wheel.Energy (E)
variable {c : Params} (u : Flight c)

def loc (c : Params) (b : Bool) (x : ℝ) :=
  if b then left c (FourCycles.Saddle.F c c.A+x) else right c (FourCycles.Saddle.F c c.A+x)
def speed (b : Bool) (x : ℝ) := u.velocity (loc c b x)
def force (c : Params) (b : Bool) (x : ℝ) := W c (loc c b x)

theorem common (ht : c.θ=0) : u.high=u.low ∧ u.low<1/2 := by
  open Bautin.Sky.Flight in
  have hk : 0<c.k := sub_pos.mpr u.good.upper
  have hq := u.good.positive
  have hh := u.north.shape hk u.good.endneg
  have he : Flight.rho u.high-Flight.rho u.low= -c.k*c.θ := by
    unfold Flight.high Flight.low Flight.rho Params.θ
    rw [←hh.2.1]
    field_simp
    ring
  have hl : u.low<1/2 := by unfold Flight.low;rw [div_lt_iff₀ (show 0<1+2*c.q by positivity)];linarith
  have hu : u.high<1/2 := by unfold Flight.high;linarith only [hh.2.2.1]
  have ha : (u.high-u.low)*(1-u.high-u.low)=0 := by rw [ht] at he;unfold Flight.rho at he;linarith only [he]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (by linarith only [hl,hu])),hl⟩

theorem base_cont : Continuous u.base := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp := u.pos x
  have hq := u.good.positive
  have hk : 0<c.k := sub_pos.mpr u.good.upper
  have hy := (u.dy x).continuousAt
  have he := (FourCycles.Saddle.S_deriv c hp).continuousAt.comp hy
  unfold Flight.base FourCycles.Saddle.F FourCycles.Saddle.K
  fun_prop (disch := positivity)

theorem sufficient {P : ℝ → Prop} (h : c.saddleRange) {b : Bool}
    (hg : ∀ᶠ t in (if b then atBot else atTop),P t) :
    ∀ᶠ x in atTop,∃t,u.base t=x ∧ (if b then u.y t<c.A else c.A<u.y t) ∧ P t := by
  cases b
  · obtain ⟨r,hr⟩ := eventually_atTop.mp ((u.top.eventually (eventually_gt_atTop c.A)).and hg)
    filter_upwards [eventually_ge_atTop (u.base r)] with x hx
    obtain ⟨s,hs,he⟩ := ((eventually_ge_atTop r).and (u.toward_north.1.eventually (eventually_ge_atTop x))).exists
    obtain ⟨t,ht,hv⟩ := intermediate_value_Icc hs (base_cont u).continuousOn ⟨hx,he⟩
    exact ⟨t,hv,hr t ht.1⟩
  obtain ⟨r,hr⟩ := eventually_atBot.mp ((u.bottom.eventually (gt_mem_nhds h.1)).and hg)
  filter_upwards [eventually_ge_atTop (u.base r)] with x hx
  obtain ⟨s,hs,he⟩ := ((eventually_le_atBot r).and ((u.from_west h).1.eventually (eventually_ge_atTop x))).exists
  obtain ⟨t,ht,hv⟩ := intermediate_value_Icc' hs (base_cont u).continuousOn ⟨hx,he⟩
  exact ⟨t,hv,hr t ht.2⟩

theorem base_eq (t : ℝ) : FourCycles.Saddle.F c c.A+u.base t=FourCycles.Saddle.height c (u.y t) := by
  rw [FourCycles.Saddle.height_eq c (by linarith [u.good.positive])]
  rfl
theorem place {t : ℝ} {b : Bool} (h : c.saddleRange)
    (hy : if b then u.y t<c.A else c.A<u.y t) : loc c b (u.base t)=u.y t := by
  unfold loc
  rw [base_eq]
  cases b
  · exact FourCycles.Saddle.right_inv c h (show c.A<u.y t from hy).le
  exact FourCycles.Saddle.left_inv c h (u.pos _) (show u.y t<c.A from hy).le

theorem end_limit (b : Bool) (h : c.saddleRange) (ht : c.θ=0) :
    Tendsto (fun x=>speed u b x/x) atTop (𝓝 u.low) := by
  have hv : Tendsto u.pace (if b then atBot else atTop) (𝓝 u.low) := by
    cases b
    · rw [←(common u ht).1];exact u.toward_north.2.2
    exact (u.from_west h).2.2
  intro s hs
  change ∀ᶠ x in atTop,speed u b x/x∈s
  filter_upwards [sufficient u h (hv.eventually hs)] with x hx
  obtain ⟨t,rfl,hy,hh⟩ := hx
  rw [speed,place u h hy]
  exact hh
end Wing
end Chambers.Ascend.Dune

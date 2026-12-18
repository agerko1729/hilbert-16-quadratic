import AscendShelfGrid261
import AscendShelfGuard261

/-! Uniform parameter bounds at bounded translation
labels, and a separate lower label bound at every
possible opposite connection. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin.Sky (Flight)
open Bautin.Sky.Press (north)
variable {x : U} {p : Params} {v : Site}

def carry (p : Params) := (1-p.A)*north p+((2*p.q-1)*north p+1)*Bautin.Sky.off p
def head (p : Params) := (p.C+(1+p.q)*p.t^2)*(1-p.A)
def foot (p : Params) := offset p*(1-p.A)
def cost (p : Params) := |sunken p|+|carry p|+|head p|+|foot p|

theorem cost_reg (hq : 0<v.1.1) (hr : v.1.1<1) : ContinuousAt (fun w => cost (form w)) v := by
  have hk := sub_pos.mpr hr
  simp only [cost,carry,head,foot,north,Bautin.Sky.off,sunken,weight,offset,form,Params.t,Params.θ,Params.k]
  fun_prop (disch:=positivity)

theorem cost_bound (hw : LargerSide p) :
    ∃ B,∀ w (h : Approach x w), angularGap h.chart=angularGap p → h.chart.q≤p.q → cost h.chart≤B := by
  have hc : ContinuousOn (fun v => cost (form v)) (bed p 0) := by
    intro v hv
    obtain ⟨hq,_⟩ := bed_ok hw hv
    exact (cost_reg ((by norm_num : (0:ℝ)<1/3).trans_le hq.1) (hq.2.trans_lt hw.right)).continuousWithinAt
  obtain ⟨B,hB⟩ := ((bed_compact hw 0).image_of_continuousOn hc).bddAbove
  refine ⟨B,fun w h he hq => ?_⟩
  let u := (h.chart.q,h.chart.A)
  have hv : plan p (u,0)∈bed p 0 := ⟨_,⟨h.in_grid hq,by simp⟩,rfl⟩
  have hr : cost (form (plan p (u,0)))=cost h.chart := by
    change cost (form (plan p (u,h.chart.e)))=cost h.chart
    rw [h.on_plan he]
  rw [←hr]
  exact hB (mem_image_of_mem _ hv)

theorem Approach.back_cost (h : Approach x v) (u : Flight h.chart.flipped) : |h.chart.e|≤cost h.chart := by
  let p := h.chart
  have hs := red_eq (p:=p) h.focused
  change head p-p.e=p.β at hs
  have hg : 0<p.β := h.focused.amplitude
  have hl : -(|sunken p|+|carry p|)≤p.e := by
    rcases h.back u with hd|hd
    · have hh : sunken p≤p.e := hd.2
      linarith only [hh,neg_abs_le (sunken p),abs_nonneg (carry p)]
    have he : side p=p.e+carry p := by unfold side carry Bautin.Sky.railB;ring
    change 0<side p at hd
    linarith only [he,hd,abs_nonneg (sunken p),le_abs_self (carry p)]
  change |p.e|≤cost p
  unfold cost
  rw [abs_le]
  constructor <;> linarith only [hl,hs,hg,abs_nonneg (sunken p),abs_nonneg (carry p),
    abs_nonneg (head p),abs_nonneg (foot p),le_abs_self (head p)]

theorem Approach.label_reg (h : Approach x v) : ContinuousAt (fun w => label (form w)) v := by
  have hq : 0<v.1.1 := h.range.left
  have hk : 0<1-v.1.1 := sub_pos.mpr h.range.right
  have hr : 0<1+v.1.1-(1-v.1.1)*v.2.1 := h.room_pos
  simp only [label,offset,scale,room,form,Params.k];fun_prop (disch:=positivity)

theorem back_bound (hw : LargerSide p) :
    ∃ L,∀ w (h : Approach x w), angularGap h.chart=angularGap p → h.chart.q≤p.q →
      Nonempty (Flight h.chart.flipped) → L≤label h.chart := by
  obtain ⟨B,hB⟩ := cost_bound (x:=x) hw
  have hc : ContinuousOn (fun w => label (form w)) (hull x p B) :=
    fun _ h => (hull_ok hw h).some.label_reg.continuousWithinAt
  obtain ⟨L,hL⟩ := ((hull_compact hw x B).image_of_continuousOn hc).bddBelow
  exact ⟨L,fun w h he hq hu => hL (mem_image_of_mem _
    (h.in_hull he hq ((h.back_cost hu.some).trans (hB _ _ he hq))))⟩

theorem Approach.ceiling_scale (h : Approach x v) (hw : LargerSide p) (hq : h.chart.q≤p.q) :
    scale h.chart h.chart.A≤Real.exp (2/p.k) := by
  have hp : 0<p.k := sub_pos.mpr hw.right
  have hk : p.k≤h.chart.k := by unfold Params.k;linarith only [hq]
  have hr : room h.chart h.chart.A≤2 := by
    unfold room
    linarith only [h.range.right,mul_pos (hp.trans_le hk) h.range.pos]
  apply Real.exp_monotone
  exact (div_le_div_of_nonneg_right ((Real.log_le_self h.room_pos.le).trans hr) (hp.trans_le hk).le).trans
    (div_le_div_of_nonneg_left (by norm_num) hp hk)

theorem label_bound (hw : LargerSide p) (L : ℝ) :
    ∃ B,∀ w (h : Approach x w), angularGap h.chart=angularGap p → h.chart.q≤p.q →
      L≤label h.chart → |h.chart.e|≤B := by
  obtain ⟨B,hB⟩ := cost_bound (x:=x) hw
  refine ⟨B+|L| * Real.exp (2/p.k),fun w h he hq hl => ?_⟩
  let r := h.chart
  have hs : cost r≤B := hB w h he hq
  have hf := label_force r
  change foot r+label r*scale r r.A=r.e at hf
  have hu : head r-r.e=r.β := red_eq h.focused
  have hv : 0<r.β := h.focused.amplitude
  have ha : -|L| * Real.exp (2/p.k)≤label r*scale r r.A :=
    (mul_le_mul_of_nonpos_left (h.ceiling_scale hw hq) (neg_nonpos.mpr (abs_nonneg L))).trans
    (mul_le_mul_of_nonneg_right ((neg_abs_le L).trans hl) (scale_pos r r.A).le)
  change |r.e|≤_
  unfold cost at hs
  rw [abs_le]
  constructor <;> linarith only [hs,hf,hu,hv,ha,abs_nonneg (sunken r),abs_nonneg (carry r),
    abs_nonneg (head r),abs_nonneg (foot r),neg_abs_le (foot r),le_abs_self (head r),
    mul_nonneg (abs_nonneg L) (Real.exp_pos (2/p.k)).le]

end Chambers.Ascend.Shelf
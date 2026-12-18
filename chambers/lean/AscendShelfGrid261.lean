import AscendShelfSeptic261

/-! Compact continuation range at fixed angular
gap and bounded horizontal forcing. The determinant
prevents loss of the mark at zero ordinate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
variable {p r : Params} {x : U} {v : Site} {B : ℝ}

def strip (p : Params) := Icc (1/3:ℝ) p.q
def grid (p : Params) := strip p ×ˢ Icc (0:ℝ) 2
def plan (p : Params) (u : Plane × ℝ) : Site := ((u.1.1,shellC p u.1.1),u.1.2,u.2,0)
def bed (p : Params) (B : ℝ) := plan p '' (grid p ×ˢ Icc (-B) B)
def hull (x : U) (p : Params) (B : ℝ) := closure {v∈bed p B | Nonempty (Approach x v)}

theorem grid_compact (p : Params) : IsCompact (grid p) := isCompact_Icc.prod isCompact_Icc
theorem plan_reg (h : LargerSide p) {u : Plane × ℝ} (hs : u.1.1∈strip p) : ContinuousAt (plan p) u := by
  have hq : 0<u.1.1 := (by norm_num : (0:ℝ)<1/3).trans_le hs.1
  have hk := sub_pos.mpr (hs.2.trans_lt h.right)
  unfold plan shellC
  fun_prop (disch:=positivity)

theorem bed_compact (h : LargerSide p) (B : ℝ) : IsCompact (bed p B) :=
  ((grid_compact p).prod isCompact_Icc).image_of_continuousOn
    (fun _ hu => (plan_reg h hu.1.1).continuousWithinAt)

theorem hull_bed (h : LargerSide p) : hull x p B⊆bed p B :=
  closure_minimal (fun _ hv => hv.1) (bed_compact h _).isClosed

theorem hull_compact (h : LargerSide p) (x : U) (B : ℝ) : IsCompact (hull x p B) :=
  (bed_compact h _).of_isClosed_subset isClosed_closure (hull_bed h)

theorem angle_eq (hq : 0<p.q) (hk : p.q<1) :
    -p.θ*p.k*(1+2*p.q)^2=angularGap p ∧
      (1+4*p.k*p.C)*(1+2*p.q)^2=1-4*angularGap p := by
  have := sub_pos.mpr hk
  constructor
  · simp only [Params.θ,Params.k,angularGap];field_simp;ring
  unfold Params.k angularGap;ring

theorem angle_same (h : LargerSide p) (hs : r.q∈strip p) (ha : 0<r.A) (he : angularGap r=angularGap p) :
    LargerSide r := by
  have hl : 0<r.q := (by norm_num : (0:ℝ)<1/3).trans_le hs.1
  have hr := hs.2.trans_lt h.right
  have hv := angle_eq h.left h.right
  have hw := angle_eq hl hr
  rw [he] at hw
  have hb : 0<(1+2*p.q)^2 := by have := h.left;positivity
  refine ⟨ha,hl,hr,?_,?_⟩
  · exact pos_of_mul_pos_left (hw.2.symm ▸ hv.2 ▸ mul_pos h.contrast hb) (sq_nonneg _)
  have hz : 0<angularGap p := hv.1 ▸ mul_pos (mul_pos (neg_pos.mpr h.theta) (sub_pos.mpr h.right)) hb
  exact neg_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left (hw.1.symm ▸ hz) (sq_nonneg _)) (sub_pos.mpr hr).le)

theorem bed_ok (h : LargerSide p) (hv : v∈bed p B) :
    (form v).q∈strip p ∧ angularGap (form v)=angularGap p ∧ 0≤(form v).A ∧ v.2.2.2=0 := by
  obtain ⟨u,⟨⟨hq,ha⟩,_⟩,rfl⟩ := hv
  refine ⟨hq,?_,ha.1,rfl⟩
  exact gap_swivel (m:=0) ((by norm_num : (0:ℝ)<1/3).trans_le hq.1) (hq.2.trans_lt h.right)

def check (p : Params) := (p.t-2*p.C*p.A-p.e)*p.A-p.t^2

theorem Approach.touch (h : Approach x v) : Touch x v :=
  mem_closure_of_tendsto h.fields (Eventually.of_forall h.members)

theorem hull_ok (h : LargerSide p) (hv : v∈hull x p B) : Nonempty (Approach x v) := by
  obtain ⟨hq,he,ha,hH⟩ := bed_ok h (hull_bed h hv)
  have ht := (by norm_num : (0:ℝ)<1/3).trans_le hq.1
  have hq' : 0<v.1.1 := ht
  have hc : ContinuousAt (fun w => check (form w)) v := by
    simp only [check,form,Params.t]
    fun_prop (disch:=positivity)
  obtain ⟨z,hz,hs⟩ := mem_closure_iff_seq_limit.mp hv
  let g := fun n => (hz n).2.some
  have hg : Touch x v := isClosed_closure.mem_of_tendsto hs (Eventually.of_forall fun n => (g n).touch)
  apply hg.approach _ hH
  apply angle_same h hq _ he
  refine ha.lt_of_ne' ?_
  intro h₀
  have hh : 0≤check (form v) := by
    apply ge_of_tendsto (hc.tendsto.comp hs)
    refine Eventually.of_forall (fun n => ?_)
    change 0≤check (g n).chart
    rw [check,←(g n).focused.sq]
    exact sq_nonneg _
  rw [check,h₀,mul_zero,zero_sub] at hh
  have ht : 0<(form v).t := by unfold Params.t;positivity
  exact (neg_neg_of_pos (sq_pos_of_pos ht)).not_ge hh

theorem Approach.on_plan (h : Approach x v) (he : angularGap h.chart=angularGap p) :
    plan p ((h.chart.q,h.chart.A),h.chart.e)=v := by
  unfold plan
  rw [←shell_eq h.range he,←grounded h.focused];rfl

theorem Approach.in_grid (h : Approach x v) (hq : h.chart.q≤p.q) : (h.chart.q,h.chart.A)∈grid p := by
  obtain ⟨_,hb⟩ := h.box
  exact ⟨⟨h.strength.1.le,hq⟩,h.range.pos.le,hb.radius.le⟩

theorem Approach.in_hull (h : Approach x v) (he : angularGap h.chart=angularGap p) (hq : h.chart.q≤p.q)
    (hb : |h.chart.e|≤B) : v∈hull x p B :=
  subset_closure ⟨⟨_,⟨h.in_grid hq,abs_le.mp hb⟩,h.on_plan he⟩,⟨h⟩⟩

end Chambers.Ascend.Shelf
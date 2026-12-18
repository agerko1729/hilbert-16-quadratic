import AscendDuetTip261
import AscendShelfSeptic261

/-! Identify the septic endpoints with the angular strips of
    the normal form in the Bautin classification. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Bautin (model opposite color Rail)
open Shelf (Site)
variable {p : Params} {z : Plane} {q c : ℝ}

def palette (z : Plane) : Params := ⟨z.1,(-z.2-z.1*(1+z.1))/((1-z.1)*(1+2*z.1)^2),1,0,0⟩
def tag (p : Params) : Plane := (p.q,angularGap p)
def series (z : Plane) (d : ℝ) : Site := ridge (palette z) (endA (palette z)) d
def area : Set Plane := Bautin.run ×ˢ Ioo 0 (1/4)

theorem palette_gap (hz : z∈area) : angularGap (palette z)=z.2 := by
  have h₁ : 0<1+2*z.1 := by linarith only [hz.1.1]
  have h₂ := sub_pos.mpr hz.1.2
  have : 0<z.1 := lt_trans (by norm_num) hz.1.1
  simp only [angularGap,palette];field_simp;ring

theorem angle_gap (hq : 0<p.q) (hk : p.q<1) :
    angularGap p= -p.θ*p.k*(1+2*p.q)^2 ∧ 1-4*angularGap p=(1+2*p.q)^2*(1+4*p.k*p.C) := by
  have h₁ := sub_pos.mpr hk
  simp only [angularGap,Params.θ,Params.k]
  constructor
  · field_simp;ring
  ring

theorem palette_side (hz : z∈area) : LargerSide (palette z) := by
  let p := palette z
  have hq : 0<p.q := lt_trans (by norm_num) hz.1.1
  have hk : p.q<1 := hz.1.2
  obtain ⟨ha,hb⟩ := angle_gap hq hk
  rw [palette_gap hz] at ha hb
  refine ⟨zero_lt_one,hq,hk,pos_of_mul_pos_right (hb.symm.trans_gt (by linarith only [hz.2.2])) (sq_nonneg _),?_⟩
  exact neg_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left (ha.symm.trans_gt hz.2.1) (sq_nonneg _))
    (sub_nonneg.mpr hk.le))

theorem tag_mem (hp : LargerSide p) (hq : 1/3<p.q) : tag p∈area := by
  obtain ⟨ha,hb⟩ := angle_gap hp.left hp.right
  have hs := sq_pos_of_ne_zero hp.hp.2.2.2
  change p.q∈Bautin.run ∧ angularGap p∈Ioo 0 (1/4)
  exact ⟨⟨hq,hp.right⟩,ha.symm ▸ mul_pos (mul_pos (neg_pos.mpr hp.theta) (left_k hp)) hs,
    by linarith only [hb,mul_pos hs hp.contrast]⟩

theorem series_tag (hp : LargerSide p) (d : ℝ) : series (tag p) d=ridge p (endA p) d := by
  have hc : (palette (tag p)).C=p.C := (Shelf.shell_eq hp rfl).symm
  have hq : (palette (tag p)).q=p.q := rfl
  simp only [series,ridge,endA,crest,Params.θ,Params.t,Params.k,hq,hc]

theorem palette_end (hz : z∈area) : Place (palette z) (endA (palette z)) :=
  end_place (palette_side hz) hz.1.1

theorem series_cont (hz : z∈area) (d : ℝ) : ContinuousAt (fun u=>series u d) z := by
  have h₁ : 0<1+2*z.1 := by linarith only [hz.1.1]
  have h₂ := sub_pos.mpr hz.1.2
  have h₃ := sub_pos.mpr (palette_end hz).lower
  simp only [endA,Params.k,palette] at h₃
  simp only [series,ridge,endA,crest,Params.θ,Params.t,Params.k,palette]
  fun_prop (disch:=positivity)

theorem restored (hz : z∈area) : param (series z 0)=opposite z.1 (color z.1 z.2) := by
  let h := (ridge_zone (palette_side hz) (palette_end hz) (b:=0) le_rfl).flat
  have hg := (Shelf.grade_zero h.focus).mp (tip_zero (palette_end hz))
  obtain ⟨c,hc,he⟩ := h.focus.restore hg (tip_five (palette_side hz))
  have hh := gap_form hc
  rw [he] at hh
  have hf : Bautin.gap z.1 c=z.2 := hh.symm.trans (palette_gap hz)
  have ht := hc.colored
  change color z.1 (Bautin.gap z.1 c)=c at ht
  rw [hf] at ht
  rw [ht];exact he.symm

theorem wall_eq (hz : z∈area) : Bautin.wall z.2 z.1 ↔ circuit (model (param (series z 0))) := by
  rw [restored hz]
  obtain ⟨h,_⟩ := Bautin.colored hz.1.1 hz.1.2 hz.2.1
  constructor
  · exact fun he => h.pull he.2
  intro he
  have hh := h.toRange.push.inverse.orbital.carry_circuit he
  have ht := Bautin.circuit_scale (inv_ne_zero h.nz) hh
  rw [smul_smul,inv_mul_cancel₀ h.nz,one_smul] at ht
  exact ⟨hz.1,h.horizontal_push.orbital.carry_circuit ht⟩

end Chambers.Ascend.Duets

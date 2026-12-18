import AscendEachMatched261

/-! The matched rays vary over a convex box in the
    direction gap and the rescaled ordinate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky.Press (north)
variable {p r : Params} {t : ℝ} {z : Base}

def unitBox : Set Base := Ioo 0 1 ×ˢ Ioo 0 (1/4) ×ˢ Icc 0 1
theorem unit_convex : Convex ℝ unitBox := (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Icc _ _))

def a₀ (q : ℝ) := (1-q)/(1+q)
def a₁ (q : ℝ) := (1+q)/(1-q)
def distance (p : Params) := (p.A-a₀ p.q)/(a₁ p.q-a₀ p.q)
def coord (p : Params) : Base := (p.q,angularGap p,distance p)
def pin (z : Base) := a₀ z.1+(a₁ z.1-a₀ z.1)*z.2.2
def grid (z : Base) := fit (palette (z.1,z.2.1)) (pin z,0,0)

theorem ordered {q : ℝ} (h : 0<q) (hk : q<1) : 0<a₀ q ∧ a₀ q<1 ∧ 1<a₁ q := by
  have hp := add_pos zero_lt_one h
  have hv := sub_pos.mpr hk
  exact ⟨div_pos hv hp,(div_lt_one hp).mpr (by linarith only [h]),(one_lt_div hv).mpr (by linarith only [h])⟩

theorem central_eq (w : LargerSide p) : Central p ↔ p.A∈Icc (a₀ p.q) (a₁ p.q) := by
  unfold Central a₀ a₁ Params.k
  rw [mem_Icc,div_le_iff₀ (add_pos zero_lt_one w.left),le_div_iff₀ (sub_pos.mpr w.right),mul_comm (1-p.q)]

theorem coord_in (w : LargerSide p) (h : Central p) : coord p∈unitBox := by
  obtain ⟨ha,hb⟩ := angle_gap w.left w.right
  have hs := sq_pos_of_ne_zero w.hp.2.2.2
  obtain ⟨_,hl,hr⟩ := ordered w.left w.right
  have hd := sub_pos.mpr (hl.trans hr)
  have hv := (central_eq w).mp h
  exact ⟨⟨w.left,w.right⟩,⟨ha.trans_gt (mul_pos (mul_pos (neg_pos.mpr w.theta) (left_k w)) hs),
    by change angularGap p<1/4;linarith only [hb,mul_pos hs w.contrast]⟩,
    div_nonneg (sub_nonneg.mpr hv.1) hd.le,(div_le_one hd).mpr (sub_le_sub_right hv.2 _)⟩

theorem grid_range (hz : z∈unitBox) : LargerSide (grid z) ∧ Central (grid z) := by
  let p := grid z
  obtain ⟨h₀,hl,hr⟩ := ordered hz.1.1 hz.1.2
  have hd := sub_pos.mpr (hl.trans hr)
  have ht : pin z∈Icc (a₀ z.1) (a₁ z.1) := by
    unfold pin
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hd.le hz.2.2.1)
    linarith only [mul_le_mul_of_nonneg_left hz.2.2.2 hd.le]
  have hq : 0<p.q := hz.1.1
  have hk : p.q<1 := hz.1.2
  obtain ⟨ha,hb⟩ := angle_gap hq hk
  have he : angularGap p=z.2.1 := by
    have h₁ : 0<1+2*z.1 := by linarith only [hz.1.1]
    have h₂ := sub_pos.mpr hz.1.2
    have : 0<z.1 := hz.1.1
    simp only [p,grid,fit,angularGap,palette];field_simp;ring
  rw [he] at ha hb
  have hp : LargerSide p :=
    ⟨h₀.trans_le ht.1,hq,hk,pos_of_mul_pos_right (hb.symm.trans_gt (by linarith only [hz.2.1.2])) (sq_nonneg _),
    neg_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left (ha.symm.trans_gt hz.2.1.1) (sq_nonneg _)) (sub_nonneg.mpr hk.le))⟩
  exact ⟨hp,(central_eq hp).mpr ht⟩

def bundle (t : ℝ) (z : Base) := model (matched (grid z) t)
theorem own (w : LargerSide p) (t : ℝ) : bundle t (coord p)=model (matched p t) := by
  obtain ⟨_,hl,hr⟩ := ordered w.left w.right
  have he : (grid (coord p)).A=p.A := by
    change a₀ p.q+(a₁ p.q-a₀ p.q)*distance p=p.A
    unfold distance
    rw [mul_div_cancel₀ _ (sub_pos.mpr (hl.trans hr)).ne',add_sub_cancel]
  have hc : (grid (coord p)).C=p.C := (Shelf.shell_eq w rfl).symm
  have hq : (grid (coord p)).q=p.q := rfl
  simp only [bundle,matched,shape,fit,lift,weight,Params.θ,Params.k,hq,hc,he]

theorem bundle_cont (hz : z∈unitBox) : ContinuousAt (fun w:ℝ × Base=>bundle w.1 w.2) (t,z) := by
  have hq := hz.1.1
  have hk := sub_pos.mpr hz.1.2
  simp only [bundle,matched,shape,grid,palette,pin,a₀,a₁,model,fit,lift,weight,Params.θ,Params.k]
  fun_prop (disch:=positivity)

theorem load_cont (hz : z∈unitBox) : ContinuousAt (fun w:ℝ × Base=>load (grid w.2) w.1) (t,z) := by
  have hq := hz.1.1
  have hk := sub_pos.mpr hz.1.2
  simp only [load,B,τ,J,north,Params.k,grid,fit,palette,pin,a₀,a₁]
  fun_prop (disch:=positivity)

theorem thin (hz : z∈unitBox) : ∀ᶠw in 𝓝 ((0:ℝ),z),0<w.1 → w.2∈unitBox → bundle w.1 w.2∈U := by
  obtain ⟨ha,hc⟩ := grid_range hz
  filter_upwards [(bundle_cont hz).eventually (matched_clear ha hc),
    (load_cont hz).eventually_mem (Iio_mem_nhds (load_zero ha))] with w hc hv ht hz
  obtain ⟨ha,hh⟩ := grid_range hz
  obtain ⟨b,hb,he,hr⟩ := matched_plank ha ht.le hv.le
  exact hb.valid hh (hr.symm ▸ mul_pos (mul_pos b.u_pos ht) (add_pos ha.pos b.S_pos)) he hc

end Chambers.Ascend.Duets.OneEach
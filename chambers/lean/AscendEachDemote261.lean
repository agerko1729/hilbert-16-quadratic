import AscendEachCold261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

open Shelf (rate grade)
open Bautin.Sky.Press (V)

def backStep (p : Params) (ε : ℝ) : Base := (-p.direction.A,-p.direction.e+ε,-Shelf.rate p)

theorem back_down (h : Alert x p) (w : Focused p) (hn : grade p<0) (hv : 0<s) :
    Down p (backStep p s) := by
  let hw := h.close.side
  have hu := Shelf.advance hw (zero_lt_one.trans h.room)
  have ha := add_pos zero_lt_one hw.pos
  have he : (Bautin.Sky.Press.V p).2.2<Shelf.rate p := by unfold Shelf.rate;linarith only [div_neg_of_neg_of_pos hn ha]
  refine ⟨(neg_neg_of_pos hu).le,?_,?_,.inr ?_⟩
  · unfold Gain backStep
    constructor
    · linarith only [mul_pos hu hv]
    linarith only [mul_lt_mul_of_pos_left he hu]
  · have hb : p.β/(1+p.A)<p.direction.A*p.β := by
      rw [Shelf.step,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right ha]
      simpa using mul_lt_mul_of_pos_right h.room w.amplitude
    unfold effect backStep slack
    rw [Shelf.red_eq w]
    linarith only [hb,Shelf.red_rate hw w,hv,mul_neg_of_pos_of_neg (left_k hw) hw.theta]
  unfold buoy backStep
  rw [Shelf.rate_eq hw w]
  linarith only [mul_pos hw.pos hv]

theorem back_press (k : Mark p a) (hh : p.R p.A=0) (hn : grade p<0) (hs : unitAt p (a (base p)) r) :
    col (gapD p a) (0,backStep p 0) (r,base p)<0 := by
  let D := gapD p a
  let u := Joint.loc p r
  have h₀ : D u=0 := sub_eq_zero.mpr hs.1.fix
  obtain ⟨w⟩ := Joint.raw k.smooth k.upper hs.1.zero hs.1.ray h₀
  obtain ⟨m,hm⟩ := w.regular k.region.hp
  have hd : DifferentiableAt ℝ D u := w.disp.differentiableAt
  have hf : col D rad u=0 := by rw [show u=(r,base p) from rfl,←radial hd];exact hs.2
  have hx := hm.unforced h₀ hf k.region hh rfl
  have hb := Joint.positive_bias k.region k.smooth hs.1 hd hf
  have hy : (0,backStep p 0)= -Joint.pivot p 0+(grade p/(1+p.A)) • bias := by
    ext <;> simp [backStep,Shelf.rate,Joint.pivot,Joint.pure,bias,Bautin.Sky.Press.V] <;> ring
  change col D _ u<0
  unfold col at hx ⊢
  rw [hy,map_add,map_smul,map_neg,smul_eq_mul,hx,neg_zero,zero_add]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hn (add_pos zero_lt_one k.region.pos)) hb

theorem back_guard (h : Alert x p) (k : Mark p a) (hh : p.R p.A=0)
    (hs : unitAt p (a (base p)) r) : grade p<0 ∧ Guard p a r (slice x p) (backStep p 0) := by
  obtain ⟨he,w⟩ := h.flat k hh
  have hn : Hopf.first (model p) (vertex p)<0 := lt_of_not_ge (fun hn=>(w.falls hn hs.1).ne hs.2)
  have hg := (Shelf.grade_neg w).mpr hn
  refine ⟨hg,ordinary (σ:=1) k hs ?_ (by simpa using back_press k hh hg hs)⟩
  let u := hs.1
  obtain ⟨l,hl,hl'⟩ := negative_test ((evalu _ _).symm.trans w.zero) ((trace _ _).symm.trans w.weak)
    ((determinant _ _).symm.trans_gt w.positive) hn u.ray.pos
  have hp : ∀ᶠz in 𝓝 (r,base p),HasRay (fit p z.2).field (a z.2) z.1 :=
    (regular_ray (fit_reg p).contDiffAt.analyticAt k.smooth u.ray u.zero).2
  have hp' : ∀ᶠy in 𝓝 r,HasRay p.field (a (base p)) y :=
    (show ContinuousAt (fun y=>(y,base p)) r by fun_prop).eventually hp
  obtain ⟨q,b,hq,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp'
  obtain ⟨R,h₁,h₂⟩ := exists_between hq.2
  have hv : Duets.Span p (a (base p)) l R := by
    intro s hs
    rcases le_total s r with ht|ht
    · exact disk_return u.periodic u.surrounds u.zero (horiz p) u.ray.pos u.launch_mem s ⟨hl.1.trans_le hs.1,ht⟩
    exact hb ⟨hq.1.trans_le ht,hs.2.trans_lt h₂⟩
  rw [←he] at hl'
  exact ((k.barrier ⟨hl.2,h₁⟩ hv).1 hl').mono fun _ hu hv=>by simpa using hu hv

end Chambers.Ascend.Duets.OneEach

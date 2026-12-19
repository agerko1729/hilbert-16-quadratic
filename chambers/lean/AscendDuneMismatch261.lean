import AscendDuneWing261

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

theorem change_speed {x : ℝ} (b : Bool) (h : c.saddleRange) (hy : 0<loc c b x)
    (hn : loc c b x≠c.A)
    (hd : HasDerivAt (loc c b) (heightD c (loc c b x))⁻¹ x) :
    HasDerivAt (E (speed u b)) (speed u b x-force c b x) x := by
  have hk : heightD c (loc c b x) ≠ 0 := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact (FourCycles.Saddle.heightD_left c hy h).ne
    exact (FourCycles.Saddle.heightD_right c hy h).ne'
  apply ((u.energy h hy hn).comp x hd).congr_deriv
  unfold speed force
  field_simp

theorem run (b : Bool) (h : c.saddleRange) :
    ∀ᶠ x in atTop, 0<loc c b x ∧ (if b then loc c b x<c.A else c.A<loc c b x) ∧
      FourCycles.Saddle.height c (loc c b x)=FourCycles.Saddle.F c c.A+x ∧
      HasDerivAt (E (speed u b)) (speed u b x-force c b x) x := by
  filter_upwards [sufficient u h (b:=b) (Eventually.of_forall (fun _ => True.intro))] with x hx
  obtain ⟨t,rfl,hy,_⟩ := hx
  have he := place u h hy
  have hp := u.pos t
  have hn : u.y t≠c.A := by
    cases b
    · exact (show c.A<u.y t from hy).ne'
    exact (show u.y t<c.A from hy).ne
  have ht := base_eq u t
  have hv : FourCycles.Saddle.F c c.A+u.base t∈Ioc 0 (FourCycles.Saddle.height c (u.y t)) :=
    ⟨(FourCycles.Saddle.height_pos c h hp hn).trans_eq ht.symm,ht.le⟩
  refine ⟨he.symm ▸ hp,by rwa [he],by rw [he,ht],change_speed u b h (he.symm ▸ hp) (he.trans_ne hn) ?_⟩
  have ha := (hasDerivAt_id (u.base t)).const_add (FourCycles.Saddle.F c c.A)
  cases b
  · have hd := ((right_spec c h hy hv).2.2.2.comp (u.base t) ha).congr_deriv (mul_one _)
    exact hd
  exact ((left_spec c h hp hy hv).2.2.2.comp (u.base t) ha).congr_deriv (mul_one _)

def degreeGap (x : ℝ) := (E (speed u false) x-E (speed u true) x)^2/x^4
theorem delta_eq (x : ℝ) :
    degreeGap u x=(((speed u false x/x)^2-(speed u true x/x)^2)/2)^2 := by
  unfold degreeGap E;ring
theorem end_zero (h : c.saddleRange) (ht : c.θ=0) : Tendsto (degreeGap u) atTop (𝓝 0) := by
  have hh := ((((end_limit u false h ht).pow 2).sub ((end_limit u true h ht).pow 2)).div_const 2).pow 2
  simpa only [←delta_eq,sub_self,zero_div,zero_pow (by decide : 2≠0)] using hh

theorem signed_gap {a b d e x : ℝ} (ha : 0<a) (hb : 0<b) (hg : (e-d)*(a-b)<0) (he : a+b<x) :
    0<(a^2/2-b^2/2)*(x*(a-b-(e-d))-2*(a^2/2-b^2/2)) := by
  have hx := (add_pos ha hb).trans he
  have hA := mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr he.le)
  have ht := mul_neg_of_pos_of_neg hx hg
  have hB := mul_pos (add_pos ha hb) (sub_pos.mpr (ht.trans_le hA))
  linarith only [hB]

theorem rise (h : c.saddleRange) (ht : c.θ=0) (hw : Mismatch c) :
    ∀ᶠ x in atTop,0<deriv (degreeGap u) x ∧ 0<degreeGap u x := by
  have ha := (common u ht).2
  filter_upwards [run u true h,run u false h,eventually_gt_atTop (0:ℝ),
    (end_limit u true h ht).eventually (gt_mem_nhds ha),
    (end_limit u false h ht).eventually (gt_mem_nhds ha)] with x hl hr hx h₁ h₂
  have hv := u.contrary h hw hl.1 hl.2.1 hr.2.1 (hl.2.2.1.trans hr.2.2.1.symm)
  have hd : speed u false x+speed u true x<x := by
    linarith only [(div_lt_iff₀ hx).mp h₁,(div_lt_iff₀ hx).mp h₂]
  have hg : 0<(E (speed u false) x-E (speed u true) x)*
      (x*(speed u false x-speed u true x-(force c false x-force c true x))-2*(E (speed u false) x-E (speed u true) x)) :=
    signed_gap (u.live hr.1) (u.live hl.1) hv hd
  have hn : E (speed u false) x-E (speed u true) x≠0 := left_ne_zero_of_mul hg.ne'
  refine ⟨?_,div_pos (sq_pos_of_ne_zero hn) (pow_pos hx _)⟩
  have hp := (((hr.2.2.2.sub hl.2.2.2).pow 2).div ((hasDerivAt_id x).pow 4) (pow_ne_zero _ hx.ne'))
  change HasDerivAt (degreeGap u) _ x at hp
  rw [hp.deriv]
  simp only [Pi.pow_apply,id_eq]
  apply div_pos _ (by positivity)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq,mul_one,Pi.sub_apply,Pi.pow_apply]
  linarith only [mul_pos (pow_pos hx 3) hg]

include u in
theorem impossible (h : c.saddleRange) (hw : Mismatch c) : False := by
  by_cases ht : c.θ=0
  swap;exact u.impossible h ht hw
  obtain ⟨t,hr⟩ := eventually_atTop.mp (rise u h ht hw)
  have hh : StrictMonoOn (degreeGap u) (Ici t) := strictMonoOn_of_deriv_pos (convex_Ici t)
    (fun x hx => (differentiableAt_of_deriv_ne_zero ((hr x hx).1.ne')).continuousAt.continuousWithinAt)
    (fun x hx => (hr x (interior_subset hx)).1)
  obtain ⟨s,hs,hv⟩ := ((eventually_gt_atTop t).and ((end_zero u h ht).eventually (gt_mem_nhds (hr t le_rfl).2))).exists
  exact hv.not_gt (hh (mem_Ici.mpr le_rfl) hs.le hs)

end Wing
end Chambers.Ascend.Dune

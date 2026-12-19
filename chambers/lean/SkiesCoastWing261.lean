import SkiesCoastDip261
import EscapeGraph261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Arc
open Chambers.Affine Trine Chart Wheel
variable {w:Data} (g:Arc w)
def floorY:=g.y g.dip
theorem center:g.floorY<1/w.C:=by
  let y:=g.floorY
  have hy:0<y:=g.pos g.dip
  have hx:g.x g.dip= -1/y:=(eq_div_iff hy.ne').mpr (by have he:=g.turn;change g.x g.dip*y+1=0 at he;linarith only [he])
  have hF:0<(vel w.f (-1/y,y)).1:=by rw [←hx];exact g.swept
  have he:Gain.R w.f (1/y)*y^2=(vel w.f (-1/y,y)).1:=by
    unfold Gain.R vel hom
    rw [show w.f 6=1 from w.param 1]
    dsimp;field_simp;ring
  have ht:=pos_of_mul_pos_left (hF.trans_eq he.symm) (sq_nonneg _)
  rw [g.h.R₁] at ht
  have hu:1/y<w.B:=(one_div_lt hy g.h.posB).mpr (g.floor _)
  have hg:=mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg g.h.posK (sub_neg.mpr (hu.trans g.h.hA))) (sub_neg.mpr hu)
  have ha:=pos_of_mul_pos_right (pos_of_mul_pos_left ht (add_pos (one_div_pos.mpr hy) g.h.v).le) hg.le
  exact (lt_one_div hy g.h.hC).mpr (sub_pos.mp ha)
def side (b:Bool) (t:ℝ):=if b then g.dip<t else t<g.dip
theorem anti:StrictAntiOn g.y (Iic g.dip):=by
  have hc:Continuous g.y:=continuous_iff_continuousAt.mpr fun t=>(g.dy t).continuousAt
  apply strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn
  intro t ht;rw [interior_Iic] at ht
  rw [(g.dy t).deriv];exact mul_neg_of_pos_of_neg (g.inner _) (g.drop ht)
theorem mono:StrictMonoOn g.y (Ici g.dip):=by
  have hc:Continuous g.y:=continuous_iff_continuousAt.mpr fun t=>(g.dy t).continuousAt
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
  intro t ht;rw [interior_Ici] at ht
  rw [(g.dy t).deriv];exact mul_pos (g.inner _) (g.lift ht)
theorem tail (b:Bool):∃T:ℝ→ℝ,Continuous T ∧ T g.floorY=g.dip ∧
    ∀y,g.floorY<y→g.side b (T y) ∧ g.y (T y)=y:=by
  have hc:Continuous g.y:=continuous_iff_continuousAt.mpr fun t=>(g.dy t).continuousAt
  cases b
  · let u:=fun t=>g.y (-t)
    have hm:StrictMonoOn u (Ici (-g.dip)):=by
      intro s hs t ht he
      exact g.anti (show -t≤g.dip from neg_le.mp ht) (show -s≤g.dip from neg_le.mp hs) (neg_lt_neg he)
    have hv:Tendsto u atTop atTop:=g.early.comp tendsto_neg_atTop_atBot
    obtain ⟨T,hT,ht,he⟩:=Escape.tail hm (hc.comp continuous_neg) hv
    have hh:u (-g.dip)=g.floorY:=by simp [u,floorY]
    rw [hh] at ht he
    refine ⟨fun t=> -T t,hT.neg,by simp [ht],?_⟩
    intro y hy
    obtain ⟨hu,hr⟩:=he _ hy.le
    have ha:=hu.lt_of_ne (fun he=>hy.ne (hh.symm.trans ((congrArg u he).trans hr)))
    exact ⟨neg_lt.mp ha,hr⟩
  obtain ⟨T,hT,ht,he⟩:=Escape.tail g.mono hc g.big
  refine ⟨T,hT,ht,fun y hy=>?_⟩
  obtain ⟨hu,hr⟩:=he _ hy.le
  exact ⟨hu.lt_of_ne (fun he=>hy.ne ((congrArg g.y he).trans hr)),hr⟩
def clock (b:Bool):ℝ→ℝ:=(g.tail b).choose
def wing (b:Bool):ℝ→ℝ:=g.x ∘g.clock b
theorem cclock (b:Bool):Continuous (g.clock b):=(g.tail b).choose_spec.1
theorem cwing (b:Bool):Continuous (g.wing b):=(continuous_iff_continuousAt.mpr fun t=>(g.dx t).continuousAt).comp (g.cclock b)
theorem start (b:Bool):g.wing b g.floorY=g.x g.dip:=congrArg g.x (g.tail b).choose_spec.2.1
theorem good (b:Bool) {y:ℝ} (hy:g.floorY<y):g.side b (g.clock b y) ∧ g.y (g.clock b y)=y:=(g.tail b).choose_spec.2.2 _ hy
end Chambers.Skies.Median.Coast.Arc
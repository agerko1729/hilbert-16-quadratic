import SkiesPoplarCushion261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Poplar
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (speed pull)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

open Bautin.Sky (off dip g res)
open Bautin.Sky.Pull (Q_D Qy)
open FourCycles.Confinement (c₁ c₂)
variable {v:Flight p}

open Bautin.Sky.Pull (Rm RV QV)
open Yew (factor)
open Dune.Course (Lift)
open Larch.Dent (cut lip cuff arc width shut)
variable {a b r:ℝ}

def K (a b y:ℝ):=(3+(1+a)/b)/y
theorem cap (h:Area p) (hq:0<p.q) (ha:0<a) (hA:p.A≤1+a) (hb:0<b) (hy:0<y) (hs:b≤Rowan.S v y):
    |factor v y|≤K a b y:=by
  have H:0<Yew.speed v y:=v.run_pos hy
  have hh:b*(1+y)^2≤Yew.speed v y:=(le_div_iff₀ (by positivity)).mp hs
  have hj:|y-p.A|≤(1+a)*(1+y):=by
    rw [abs_le];constructor <;>linarith only [hA,h.pos,ha,hy,mul_pos ha hy]
  have hk:|(1+y)*(y-p.A)/Yew.speed v y|≤(1+a)/b:=by
    rw [abs_div,abs_mul,abs_of_pos (add_pos zero_lt_one hy),abs_of_pos H,div_le_div_iff₀ H hb]
    linarith only [mul_le_mul_of_nonneg_left hj (mul_nonneg hb.le (add_pos zero_lt_one hy).le),
      mul_le_mul_of_nonneg_left hh (add_pos zero_lt_one ha).le]
  have hu:factor v y=(1+2*p.q+(1+y)*(y-p.A)/Yew.speed v y)/y:=by unfold factor;ring
  rw [hu,K,abs_div,abs_of_pos hy,div_le_div_iff_of_pos_right hy]
  exact (abs_add_le ..).trans (add_le_add (by rw [abs_of_pos (by positivity)];linarith only [h.right]) hk)
def guard (a b y:ℝ):= -Larch.Dent.lip a y/y-K a b y*|Larch.Dent.cut a y|
theorem pays (h:Area p) (hq:0<p.q) (ha:0<a) (hA:p.A≤1+a) (hb:0<b) (hy:0<y) (hs:b≤Rowan.S v y):
    guard a b y≤amount v a y:=by
  have hv:=mul_le_mul_of_nonneg_right (cap h hq ha hA hb hy hs) (abs_nonneg (Larch.Dent.cut a y))
  rw [←abs_mul] at hv
  unfold guard amount
  linarith only [(abs_le.mp hv).1]
theorem bulge (ha:1<a) (b:ℝ):
    ∃s>0,∀y,0<y→s^2≤(y-a)^2+s*guard a b y:=by
  have hA:=zero_lt_one.trans ha
  let Z:=fun z:Plane=>guard a b z.2-z.1
  let F:=fun z:Plane=>(z.2-a)^2+z.1*Z z
  have hc:∀ᶠ x in 𝓝 (0:ℝ),∀y∈Larch.Dent.arc a,0<x→0<F (x,y):=by
    apply (show IsCompact (Larch.Dent.arc a) from isCompact_Icc).eventually_forall_of_forall_eventually
    intro y hy
    have hy':0<((0:ℝ),y).2:=(half_pos hA).trans_le hy.1
    have hr:ContinuousAt Z (0,y):=by unfold Z guard K Larch.Dent.cut Larch.Dent.lip cuff width;fun_prop (disch:=positivity)
    by_cases hy:y=a
    · subst y
      have hp:0<Z (0,a):=by
        have he:0<width a a:=by unfold width;simpa using sq_pos_of_pos (half_pos hA)
        have hf:Larch.Dent.lip a a<0:=by
          simp only [Larch.Dent.lip,max_eq_left he.le,sub_self,zero_pow two_ne_zero,mul_zero,zero_sub]
          exact mul_neg_of_pos_of_neg (mul_pos hA he) (neg_neg_of_pos he)
        simpa [Z,guard,Larch.Dent.cut] using div_pos (neg_pos.mpr hf) hA
      filter_upwards [hr.eventually_const_lt hp] with z hz hx
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hx hz)
    have hk:ContinuousAt F (0,y):=by unfold F;fun_prop
    exact (hk.eventually_const_lt (show 0<F (0,y) by simpa [F] using sq_pos_of_ne_zero (sub_ne_zero.mpr hy))).mono fun _ he _=>he
  obtain ⟨s,hs,hh⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 (a/2) from Ioo_mem_nhdsGT (half_pos hA)).and (hc.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s,hs.1,fun y hy=>?_⟩
  by_cases ht:y∈Larch.Dent.arc a
  · have hv:=hh y ht hs.1
    simp only [F,Z] at hv
    linarith only [hv]
  obtain ⟨hf,hk⟩:=shut hA ht
  simp only [guard,hf,hk,abs_zero,neg_zero,zero_div,mul_zero,sub_zero,add_zero]
  rw [Larch.Dent.arc,mem_Icc,not_and_or,not_le,not_le] at ht
  rcases ht with h|h <;>nlinarith [hs.1,hs.2]
end Chambers.Skies.Median.Haven.Poplar
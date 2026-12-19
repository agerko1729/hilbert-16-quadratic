import LagoonOuter261
import InletBay261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def Flare:=a.Frame ∧ 0<a.E
def highRoof:=max a.W (1+(a.P+1-a.offset*a.E)/(a.q*a.E))
def upper:=a.level a.highRoof
variable {a b:Sheet}
theorem Frame.climb (h:a.Frame) (hv:1<x) (hy:x<a.w):(a.level x).sign<a.sign:=by
  rw [(a.level x).sign_formula h.2.1 hv,a.sign_formula h.2.1 (hv.trans hy)]
  change a.q+a.offset/(x-1)+(a.q*(x-1)+a.offset)*a.E-a.P<_
  have hu:a.offset/(x-1)<a.offset/(a.w-1):=by
    rw [div_lt_div_iff₀ (sub_pos.mpr hv) (sub_pos.mpr (hv.trans hy))]
    exact mul_lt_mul_of_neg_left (sub_lt_sub_right hy _) h.offset_neg
  linarith only [hu,mul_nonneg (mul_pos h.1.1 (sub_pos.mpr hy)).le h.index]
theorem Frame.flare (h:a.Frame) (hv:1<a.w) (hs:0≤a.sign):a.Flare:=by
  refine ⟨h,h.index.lt_of_ne ?_⟩
  intro e
  rw [a.sign_formula h.2.1 hv,←e,mul_zero,add_zero,P] at hs
  linarith only [hs,h.1.1,div_neg_of_neg_of_pos h.offset_neg (sub_pos.mpr hv)]
theorem Frame.live (h:a.Frame):0<a.E ↔ a.bandRatio<1:=by
  rw [E,sub_pos,lt_div_iff₀ (sub_pos.mpr h.2.1.2.2),mul_comm]
  rfl
theorem Flare.upper (h:a.Flare):a.upper.Ember:=by
  let b:=a.upper
  have hh:a.v<a.highRoof:=h.1.floor.trans_le (le_max_left ..)
  have he:b.Valid:=(h.1.level _).2.1.valid h.1.1 hh
  refine ⟨he,h.1.2.1.1,?_⟩
  have hv:1<b.w:=h.1.2.1.2.2.trans hh
  have hr:(a.P+1-a.offset*a.E)/(a.q*a.E)≤a.highRoof-1:=by
    unfold highRoof;linarith only [le_max_right a.W (1+(a.P+1-a.offset*a.E)/(a.q*a.E))]
  have ht:0<b.E:=h.2
  have hm:b.P< -b.Z*b.E:=by
    rw [b.offset_val]
    change a.P<(a.q*(a.highRoof-1)+a.offset)*a.E
    linarith only [(div_le_iff₀ (mul_pos h.1.1.1 h.2)).mp hr]
  have hz:0< -b.Z:=pos_of_mul_pos_left (he.leading.trans hm) ht.le
  change 0<b.sign
  rw [b.first_E h.1.2.1 hv]
  linarith only [hm,mul_pos hz (one_div_pos.mpr (sub_pos.mpr hv))]
theorem Flare.ember (h:a.Flare) (hk:a.Ember) (hh:a.w≤x):(a.level x).Ember:=by
  rcases hh.eq_or_lt with rfl|hh
  · exact hk
  have hv:1<a.w:=h.1.2.1.2.2.trans hk.1.sorted.2.1
  exact ⟨(h.1.level _).2.1.valid h.1.1 (hk.1.sorted.2.1.trans hh),hk.2.1,
    hk.2.2.trans ((h.1.level x).climb hv hh)⟩
theorem Flare.reach (h:a.Flare) (hk:a.Ember) (hj:a.bears f):a.upper.bears f:=by
  have hc:Continuous a.level:=by unfold level;fun_prop
  rcases le_total a.w a.highRoof with hl|hl
  · exact hj.step hc (fun _ hu=>h.ember hk hu.1) hl rfl rfl
  have hg:a.upper.Flare:=⟨h.1.level _,h.2⟩
  apply hj.travel (isPreconnected_Icc.image _ hc.continuousOn) _ ⟨a.w,⟨hl,le_rfl⟩,rfl⟩ ⟨a.highRoof,⟨le_rfl,hl⟩,rfl⟩
  rintro _ ⟨u,hu,rfl⟩;exact (hg.ember h.upper hu.1).ashore
theorem flare_base {z:Space} (h:z∈tub):(base z).Flare:=by
  have hk:=base_frame (z:=z) ⟨h.1,h.2.1,h.2.2.le⟩
  refine ⟨hk,hk.live.mpr ?_⟩
  have hg:0<(base z).gate:=hk.1.1.trans hk.narrow
  change (1+z.2/(base z).gate-1)*(base z).gate<1
  rw [add_sub_cancel_left,div_mul_cancel₀ _ hg.ne']
  exact h.2.2
theorem Flare.read (h:a.Flare):a.readBase∈tub ∧ (base a.readBase).upper=a.upper:=by
  refine ⟨⟨h.1.readBase.1,h.1.ratio.1,h.1.live.mp h.2⟩,?_⟩
  have hh:=congrArg Sheet.upper h.1.shelf
  exact hh
theorem Flare.cont (h:a.Flare):ContinuousAt Sheet.upper a:=by
  have hq:=h.1.1.1.ne'
  have hv:=sub_ne_zero.mpr h.1.2.1.2.2.ne'
  have hu:=sub_ne_zero.mpr h.1.2.1.2.1.ne'
  have hr:=mul_ne_zero hq h.2.ne'
  have hc:ContinuousAt E a:=by unfold E gate chordRate;fun_prop
  unfold Sheet.upper level highRoof W offset P;fun_prop
def HighHeat (f:Coeff):=∃a:Sheet,a.Flare ∧ a.Ember ∧ a.bears f
theorem HighHeat.join (hf:HighHeat f) (hg:HighHeat g):JoinedIn U f g:=by
  have hc:ContinuousOn (upper ∘ base) tub:=by
    intro z hz
    have h:=flare_base hz
    have hn:(base z).gate≠0:=(h.1.1.1.trans h.1.narrow).ne'
    have hu:1-z.1.2≠0:=sub_ne_zero.mpr h.1.2.1.2.1.ne'
    apply ContinuousAt.continuousWithinAt
    apply h.cont.comp
    change (z.1.1+(1-z.1.1)*z.1.2)/(1-z.1.2)≠0 at hn
    unfold base gate chordRate q u
    dsimp only;fun_prop
  have hw:IsPreconnected ((upper ∘ base) '' tub):=((isPreconnected_Ioo.prod isPreconnected_Ioo).prod isPreconnected_Ioo).image _ hc
  obtain ⟨a,h,hk,hf⟩:=hf;obtain ⟨b,k,kk,hg⟩:=hg
  have ht:b.upper.bears f:=by
    apply (h.reach hk hf).travel hw _ ⟨a.readBase,h.read.1,h.read.2⟩ ⟨b.readBase,k.read.1,k.read.2⟩
    rintro _ ⟨u,hu,rfl⟩;exact (flare_base hu).upper.ashore
  exact ht.join (k.reach kk hg) k.upper.ashore
end Sheet
end Chambers.Sct.Inlet

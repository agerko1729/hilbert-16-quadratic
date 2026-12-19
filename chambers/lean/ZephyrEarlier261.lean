import ZephyrShearTip261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

abbrev Point:=(ℝ×ℝ)×(Coeff×Plane)
def before (p:Params) (m:Plane) (s w:ℝ) (x:ℝ) (v:Point):=
  ∀(c:Params) (k:Shear p c v.1.1 v.1.2),
    k.widen v.2.2=m → model c=v.2.1 → v.1.1/v.1.2<s/w →
    HasRay c.field v.2.2 (s*x/v.1.1) → Δ c v.2.2 (s*x/v.1.1)<0

theorem Shear.earlier (h:Shear p d s w) (hx:Cross d m x):
    ∀ᶠ v:Point in 𝓝 ((s,w),(model d,m)),before p (h.widen m) s w x v:=by
  let F(t:ℝ):=(Saddle.chart p).tippedGap (h.widen m) (t,s*x)
  have hz:F (s/w-1)=0:=by dsimp only [F];rw [h.tipped hx.ray,show Δ d m x=0 from sub_eq_zero.mpr hx.fix,mul_zero]
  have hh:=eventually_nhdsWithin_sign_eq_of_deriv_pos (h.derivative hx) hz
  have hc:ContinuousAt (fun v:Point=>v.1.1/v.1.2-1) ((s,w),(model d,m)):=by fun_prop (disch:=exact h.width.ne')
  filter_upwards [hc.eventually hh] with v hv c k he hg ht hs
  have ht':v.1.1/v.1.2-1<s/w-1:=by linarith only [ht]
  have hn:F (v.1.1/v.1.2-1)<0:=sign_eq_neg_one_iff.mp (hv.trans (sign_neg (sub_neg.mpr ht')))
  have hw:=k.tipped hs
  rw [mul_div_cancel₀ _ k.pos.ne',he] at hw
  exact neg_of_mul_neg_right (hw ▸ hn) k.pos.le

theorem Shear.rear (h:Shear p d s w) (hx:Cross d m x) (ht:0<d.field.trace m):
    ∀ᶠ v:Point in 𝓝 ((s,w),(model d,m)),∀(c:Params) (k:Shear p c v.1.1 v.1.2),
      k.widen v.2.2=h.widen m → model c=v.2.1 → v.1.1/v.1.2<s/w →
      c.field.eval v.2.2=0 → 0<v.2.2.2 → ∃r,Cross c v.2.2 r:=by
  obtain ⟨L,R,hL,hl,hr,hleft,_,hret⟩:=Ascend.window hx ht hx.ray.pos le_rfl
  let a:Point:=((s,w),(model d,m))
  have hi:Duets.Span d m L R:=fun _ hy=>hret _ ⟨hL.trans_le hy.1,hy.2⟩
  have hu:=Fence.Port.uniform (w:=(model d,m)) ((evalu _ _).symm.trans hx.zero) hi
  have hb:=hu.1 L ⟨le_rfl,(hl.trans hr).le⟩
  let M(v:Point):=s*x/v.1.1
  have hm:ContinuousAt M a:=by unfold M;fun_prop (disch:=exact h.pos.ne')
  have h₀:M a=x:=by dsimp [M,a];field_simp [h.pos.ne']
  have hc:ContinuousAt (fun v:Point=>v.2) a:=continuousAt_snd
  have hN:L<M a ∧ M a<R:=by rw [h₀];exact ⟨hl,hr⟩
  filter_upwards [h.earlier hx,hc.eventually hu.2,hm.eventually_mem (Ioo_mem_nhds hN.1 hN.2),
    hc.eventually (hb.eventually_mem (Ioi_mem_nhds hleft))] with v hv hu hg hj c k he he' hk hzero hpos
  have hh:Duets.Span c v.2.2 L R:=by rw [←he'] at hu;exact hu
  have hpr:0<Δ c v.2.2 L:=by change 0<Confinement.delta (field v.2.1) v.2.2 L at hj;rw [←he'] at hj;exact hj
  have hn:=hv c k he he' hk (hh _ (Ioo_subset_Icc_self hg))
  have hI:Icc L (M v)⊆Icc L R:=Icc_subset_Icc_right hg.2.le
  obtain ⟨r,hr',hz⟩:=intermediate_value_Icc' hg.1.le ((Duets.span_cont hzero hh).mono hI) ⟨hn.le,hpr.le⟩
  exact ⟨r,hzero,hpos,hh _ (hI hr'),sub_eq_zero.mp hz⟩

end Zephyr
end Chambers.Ascend.Dune

import DuneFirBank261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

theorem place_path {A:ℝ→ℝ} (h:High p) (hr:Reach f p) (he:A s=p.A) (hs:s≤t)
    (hk:∀u∈Icc s t,High (rail p (A u))) (hc:∀u∈Icc s t,ContDiffAt ℝ 1 A u)
    (hd:∀u∈Ioc s t,A u≠port p→∃r,HasDerivAt A r u ∧ 0<r*(port p-A u)):
    Reach f (rail p (A t)):=by
  apply travel (g:=fun u=>rail p (A u)) (by rwa [he,h.self]) hs _ hk
  · intro u hu
    have hw:=hk u (Ioc_subset_Icc_self hu)
    by_cases hh:A u=port p
    · exact fun hv _=>hw.static hh hv
    obtain ⟨r,hD,hR⟩:=hd u hu hh
    apply moving h.toSun (hc _ (Ioc_subset_Icc_self hu)) hD _ hw
    rw [room h.toSun,mul_left_comm];exact mul_pos h.k_pos hR
  intro u hu
  exact rail_cont (hc _ hu).continuousAt (sub_pos.mpr (hk _ hu).tail)
theorem High.lower (h:High p) (hr:Reach f p) (ha:a≤p.A) (he:port p≤a)
    (hd:0<gapD p a) (hs:5<(1+2*p.q)*(1+a)):
    High (rail p a) ∧ Reach f (rail p a):=by
  have hm {x} (hx:x∈Icc a p.A):High (rail p x):=by
    have hd':0<gapD p x:=hd.trans_le (sub_le_sub_right (mul_le_mul_of_nonneg_left hx.1 h.left.le) _)
    exact place h.toSun h.angle hd' (descending h hd' hx.2)
      (hs.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right hx.1 1) h.toSun.bank.le))
  refine ⟨hm ⟨le_rfl,ha⟩,?_⟩
  have hh:Reach f (rail p (-(-a))):=by
    apply place_path (A:=fun u=> -u) h hr (neg_neg p.A) (neg_le_neg ha)
      (fun _ hu=>hm ⟨le_neg.mpr hu.2,neg_le.mpr hu.1⟩) (by intros;fun_prop)
    intro u hu hw
    exact ⟨-1,(hasDerivAt_id' u).fun_neg,mul_pos_of_neg_of_neg (by norm_num)
      (sub_neg.mpr (lt_of_le_of_ne (he.trans (le_neg.mpr hu.2)) hw.symm))⟩
  rwa [neg_neg] at hh
theorem High.higher (h:High p) (hr:Reach f p) (ha:p.A≤a) (he:a≤port p):
    High (rail p a) ∧ Reach f (rail p a):=by
  have hm {x} (hx:x∈Icc p.A a):High (rail p x):=by
    have hd':0<gapD p x:=sub_pos.mpr (h.tail.trans_le (mul_le_mul_of_nonneg_left hx.1 h.left.le))
    exact place h.toSun h.angle hd' (contained h.toSun hd' h.angle (hx.2.trans he))
      (h.large.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right hx.1 1) h.toSun.bank.le))
  refine ⟨hm ⟨ha,le_rfl⟩,?_⟩
  apply place_path (A:=fun u=>u) h hr rfl ha (fun _ hu=>hm hu) (by intros;fun_prop)
  intro u hu hw
  exact ⟨1,hasDerivAt_id' u,mul_pos zero_lt_one (sub_pos.mpr (lt_of_le_of_ne (hu.2.trans he) hw))⟩
theorem port_data (h:Sun p) (hq:1/3<p.q):
    2<port p ∧ 0<gapD p (port p) ∧ 5<(1+2*p.q)*(1+port p):=by
  have he:2<port p:=(lt_div_iff₀ h.k_pos).mpr (by unfold Params.k;linarith)
  have hw:=mul_lt_mul_of_pos_left he h.left
  unfold gapD Params.k
  exact ⟨he,by linarith only [hw,hq],by linarith only [hw,hq,he]⟩
theorem High.port_reach (h:High p) (hr:Reach f p) (hq:1/3<p.q):
    High (rail p (port p)) ∧ Reach f (rail p (port p)):=by
  rcases le_total p.A (port p) with ht|ht
  · exact h.higher hr ht le_rfl
  have he:=port_data h.toSun hq
  exact h.lower hr ht le_rfl he.2.1 he.2.2
end Chambers.Ascend.Dune.Glade.Fir
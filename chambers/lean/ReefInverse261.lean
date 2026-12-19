import ReefQuarter261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
def inverse (H:Guide z) (a:Arg):Key:=(a.1.1.1,(a.1.2,a.2/a.1.2^2),pitch (gap H) a+a.2/a.1.2^2)
theorem lift_inverse (H:Guide z) {a:Arg} (h:0<a.1.2):lift (inverse H a,a.1.1.2)=a:=by
  change ((a.1.1,a.1.2),a.1.2^2*(a.2/a.1.2^2))=a
  rw [mul_div_cancel₀ _ (sq_pos_of_pos h).ne']
theorem solved (H:Guide z) {a:Arg} (h:0<a.1.2):problem H (inverse H a,a.1.1.2)=0:=by
  unfold problem
  rw [lift_inverse H h]
  exact sub_self _
theorem bounds (hz:z∈Domain i) (H:Guide z):∀ᶠ a in 𝓝 (center z),Strikes i a →
    inverse H a∈Quarter i ∧ |bias (inverse H a)|≤|pitch (gap H) a|:=by
  filter_upwards [formula (Domain.home hz) (Domain.away hz) H] with a hh ha
  have hp:=ha.2.1
  have hd:=ha.2.2.2
  have hc:=ha.2.2.1
  have hk:=sq_pos_of_pos hp
  have hq:0<a.2/a.1.2^2*i.s:=by rw [div_mul_eq_mul_div];exact div_pos hc hk
  rw [hh.2 hp,mul_assoc] at hd
  have hu:=neg_of_mul_neg_right hd (mul_pos hp hh.1).le
  have hv:(pitch (gap H) a+a.2/a.1.2^2)*i.s<0:=by
    apply neg_of_mul_neg_right (a:=a.1.2^2) _ hk.le
    have ht:a.1.2^2*((pitch (gap H) a+a.2/a.1.2^2)*i.s)=(a.2+a.1.2^2*pitch (gap H) a)*i.s:=by
      field_simp;ring
    rwa [ht]
  refine ⟨⟨ha.1,hp,hq,hv⟩,?_⟩
  change |a.2/a.1.2^2|≤_
  rcases sq_eq_one_iff.mp i.unit with hr|hr
  · rw [hr,mul_one] at hq hv
    rw [abs_of_pos hq]
    linarith only [hv,neg_le_abs (pitch (gap H) a)]
  rw [hr,mul_neg_one] at hq hv
  rw [abs_of_neg (neg_pos.mp hq)]
  linarith only [hv,le_abs_self (pitch (gap H) a)]
theorem back (hz:z∈Domain i) (H:Guide z):Tendsto (inverse H) (𝓝[{a|Strikes i a}] (center z)) (𝓝 (point z)):=by
  let l:=𝓝[{a|Strikes i a}] (center z)
  have hc:Tendsto id l (𝓝 (center z)):=tendsto_id.mono_left nhdsWithin_le_nhds
  have hv:Tendsto (pitch (gap H)) l (𝓝 0):=by
    rw [←base (Domain.home hz) (Domain.away hz) H]
    exact (tune_reg (Domain.home hz) H).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd:Tendsto (fun a=>bias (inverse H a)) l (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun a=>|pitch (gap H) a|) l (𝓝 0) by simpa using hv.abs)
    filter_upwards [hc.eventually (bounds hz H),eventually_mem_nhdsWithin] with a hh ha
    exact (hh ha).2
  have hh:Tendsto (fun a=>pitch (gap H) a+bias (inverse H a)) l (𝓝 0):=by simpa using hv.add hd
  have hj:Tendsto (fun a:Arg=>a.1.1.1) l (𝓝 z):=((continuous_fst.fst.fst.tendsto (center z)).comp hc)
  have hk:Tendsto (fun a:Arg=>a.1.2) l (𝓝 0):=((continuous_fst.snd.tendsto (center z)).comp hc)
  exact hj.prodMk_nhds ((hk.prodMk_nhds hd).prodMk_nhds hh)
theorem Solve.catches {H:Guide z} (s:Solve H) (hz:z∈Domain i):∀ᶠ a in 𝓝[{a|Strikes i a}] (center z),
    inverse H a∈Quarter i ∧ s.view (inverse H a)=a:=by
  let l:=𝓝[{a|Strikes i a}] (center z)
  have hc:Tendsto id l (𝓝 (center z)):=tendsto_id.mono_left nhdsWithin_le_nhds
  have hv:Tendsto (fun a=>(inverse H a,a.1.1.2)) l (𝓝 (start z)):=(back hz H).prodMk_nhds ((continuous_fst.fst.snd.tendsto (center z)).comp hc)
  filter_upwards [hv.eventually s.unique,hc.eventually (bounds hz H),eventually_mem_nhdsWithin] with a he hh ha
  refine ⟨(hh ha).1,?_⟩
  have ht:s.e (inverse H a)=a.1.1.2:=he (solved H ha.2.1)
  rw [Solve.view,ht,lift_inverse H ha.2.1]
end Lens
end Chambers.Rock.Reef
import AscendDunePlateauDrive261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index


namespace Head
variable (h:Head p)
include h
theorem pass (hs:s∈Icc p.A (idx p))
    (hx:∃ᶠt in 𝓝[<] s, t∈Icc p.A (idx p) ∧ Good (point p t)):Good (point p s):=by
  let c:=point p s
  let k:=h.path hs
  have hb:c.β=depth p s:=h.beta hs
  let F:=fun y t=>depth p t-Stream.P (point p t) y
  have hD y:HasDerivAt (F y) (slope p s-(Stream.Rill.rate p y+(1+y)*fall p s)) s:=
    (depthD (h.pos.trans_le hs.1) (h.here hs.1)).fun_sub (h.rateD hs y)
  have hP y (hy:y∈Ico (-1:ℝ) 0):∃ᶠt in 𝓝[<] s,0<F y t:=
    hx.mono fun _ ht=>sub_pos.mpr ((Stream.Rill.rear_P ht.2 (h.path ht.1).zero hy).trans_eq (h.beta ht.1))
  have hge y (hy:y∈Ico (-1:ℝ) 0):Stream.P c y≤c.β:=by
    have he:0≤F y s:=by
      by_contra! hg
      obtain ⟨_,hu,hv⟩:=((hP y hy).and_eventually
        (((hD y).continuousAt.eventually_mem (Iio_mem_nhds hg)).filter_mono nhdsWithin_le_nhds)).exists
      exact hu.not_ge hv.le
    rw [hb];exact sub_nonneg.mp he
  refine k.good (fun y hy=>lt_of_le_of_ne (hge y hy) ?_)
  intro he
  have h₁:-1<y:=lt_of_le_of_ne hy.1 (by
    intro hv;subst y;unfold Stream.P at he
    have hn:c.β=0:=by linarith only [he]
    exact k.away.ne' hn)
  have hm:IsLocalMax (Stream.P c) y:=by
    filter_upwards [Ioo_mem_nhds h₁ hy.2] with z hz
    exact (hge z (Ioo_subset_Ico_self hz)).trans_eq he.symm
  have hf:Rock.K c y=0:=(Stream.Rill.PD c hy.2.ne).deriv.symm.trans hm.deriv_eq_zero
  have hr:0<slope p s-(Stream.Rill.rate p y+(1+y)*fall p s):=by
    rw [h.response hs hy.2 he hf]
    linarith only [mul_neg_of_pos_of_neg (show 0<1+y by linarith only [h₁]) (h.negative hs.1)]
  have h₀:F y s=0:=sub_eq_zero.mpr (hb.symm.trans he.symm)
  obtain ⟨_,hu,hv⟩:=((hP y hy).and_eventually (Course.precedes (hD y) hr h₀)).exists
  exact hu.not_ge hv.le
theorem healthy (hg:Good p):∀s∈Icc p.A (idx p),Good (point p s):=by
  have h₀:Good (point p p.A):=by rw [point,h.site_same hg,Shelf.recover];exact hg
  apply Duets.forever (Q:=fun s=>Good (point p s)) h₀
  · intro s hs hk
    have hc:Good (param (site p s)):=hk
    exact ((h.steady hs.1).eventually hc.near).mono fun _ hv _=>hv
  intro s hs hp
  apply h.pass (Ioc_subset_Icc_self hs)
  apply Filter.Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT hs.1] with t ht
  exact ⟨⟨ht.1.le,ht.2.le.trans hs.2⟩,hp t ⟨ht.1.le,ht.2⟩⟩
end Head
end Plateau

end Chambers.Ascend.Dune

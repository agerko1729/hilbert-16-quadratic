import ZephyrGlenGreen261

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
variable {c : Params} {z : Plane} 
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

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
theorem left_deriv {f:ℝ→ℝ} (h:HasDerivAt f s y)
    (hh:∀ᶠu in 𝓝[<] y,f y≤f u):s≤0:=by
  by_contra! hn
  have hD:= (h.sub_const (f y)).deriv
  have hv:=eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f:=fun u=>f u-f y) (hD.symm ▸ hn) (sub_self _)
  obtain ⟨u,hu,ha,hb⟩:=((show ∀ᶠu in 𝓝[<] y,u<y from eventually_mem_nhdsWithin).and
    (hh.and (hv.filter_mono nhdsWithin_le_nhds))).exists
  exact (sub_nonneg.mpr ha).not_gt (sign_eq_neg_one_iff.mp (hb.trans (sign_neg (sub_neg.mpr hu))))
def Dry (p:Params) (i:Plane):=∀y∈Icc (-1:ℝ) p.A,0≤bed p i y
theorem Dry.bill (h:Dry p i) (hp:Sun p) (hi:0< i.1):0<p.β:=by
  have he:=h (-1) ⟨le_rfl,by linarith only [hp.pos]⟩
  have hv:=mass hi (-1)
  simp only [bed,Stream.Rill.Pi,add_neg_cancel,zero_mul,sub_zero,neg_one_sq,mul_one] at he
  linarith only [he,hv]
theorem Dry.stationary (h:Dry p i) (hy:y∈Ioc (-1:ℝ) p.A) (hn:y≠0) (hz:bed p i y=0)
    (hp:Sun p):
    2*i.2*y^2*Stream.Rill.weight i y≤y*Rock.K p y:=by
  let f:=fun v=>p.β-Stream.Rill.weight i v-Stream.P p v
  have hr:HasDerivAt f (2*i.2*y*Stream.Rill.weight i y-Rock.K p y) y:=by
    apply (((weightD i y).const_sub p.β).fun_sub (PD p hn)).congr_deriv;ring
  have he:f y=0:=by rw [soil hn] at hz;exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hn)
  have hh : ∀ᶠz in 𝓝 y,z≤p.A → f y≤f z:=by
    filter_upwards [Ioi_mem_nhds hy.1,eventually_ne_nhds hn] with z hz hn hA
    have hk:=h z ⟨le_of_lt hz,hA⟩
    rw [soil hn] at hk
    rw [he];exact nonneg_of_mul_nonneg_left hk (sq_pos_of_ne_zero hn)
  rcases hy.2.eq_or_lt with hE|hE
  · have hh':∀ᶠz in 𝓝[<] y,f y≤f z:=by
      filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hu
      exact hz (le_trans (le_of_lt hu) hy.2)
    have he:=sub_nonpos.mp (left_deriv hr hh')
    linarith only [mul_le_mul_of_nonneg_left he (hE.symm ▸ hp.pos.le)]
  have hm:IsLocalMin f y:=by
    filter_upwards [hh,Iio_mem_nhds hE] with z hz hu
    exact hz (le_of_lt hu)
  rw [←sub_eq_zero.mp (hr.deriv.symm.trans hm.deriv_eq_zero)]
  exact le_of_eq (by ring)
theorem active (h:Sun p) (hp:p.α=0) (ht:0<p.θ) (he:Ascend.score p≤0) (hr:Rule p i B)
    (hg:Dry p i) (hy:y∈Icc (-1:ℝ) p.A) (hz:bed p i y=0):
    y≠0 ∧ y<p.A ∧ 0<drift p p.β-swing p*Stream.Rill.rate p y:=by
  have hn:y≠0:=fun e=>(gate h).ne' (e ▸ hz)
  have hW:=mass hr.pos y
  have hU:=min_weight hr.pos.le hr.span y
  have hh: p.β-Stream.P p y=Stream.Rill.weight i y:=by
    have hv:=hz
    rw [soil hn] at hv
    linarith only [(mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hn)]
  have hd:=about h hp ht (hg.bill h hr.pos) he
  have hD:Danger p y:=by
    have ha: p.θ/2≤Stream.P p y:=by
      linarith only [hd.margin,hp,hr.angle,hU,hh,mul_pos ht h.pos]
    refine ⟨hy,?_⟩
    rw [Pi_value hn]
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg y)]
  have hlow: -1<y:=(hD.range h ht).1
  have hxy:=hg.stationary ⟨hlow,hy.2⟩ hn hz h
  have hj:=hr.step y hD
  have heq:=response h p.β hn
  rw [hh,show tilt p p.β=Ascend.score p from rfl] at heq
  have hA:0<1+p.A:=add_pos zero_lt_one h.pos
  have hv:0<(p.A-y)*(drift p p.β-swing p*Stream.Rill.rate p y):=by
    apply pos_of_mul_pos_right (a:=1+p.A) _ hA.le
    rw [heq,show (1+p.A)*((-p.k+y/(1+p.A))*Stream.Rill.weight i y-Ascend.score p/(1+p.A)+y*(1+y)/(1+p.A)*Rock.K p y)=
      (-p.k*(1+p.A)+y)*Stream.Rill.weight i y-Ascend.score p+(1+y)*(y*Rock.K p y) by field_simp]
    linarith only [mul_lt_mul_of_pos_right hj hW,he,
      mul_le_mul_of_nonneg_left hxy (show 0≤1+y by linarith only [hlow])]
  have hh:=pos_of_mul_pos_right hv (sub_nonneg.mpr hy.2)
  exact ⟨hn,sub_pos.mp (pos_of_mul_pos_left hv hh.le),hh⟩

end Glen

end Zephyr
end Chambers.Ascend.Dune

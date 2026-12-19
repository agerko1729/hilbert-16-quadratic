import ZephyrWaveBuffer261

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
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
def rateW (p:Params) (T e:ℝ) (v:Base) (t y:ℝ):=responseG p (amount T e p.A,0) v y+t*v.1*(v.2.1-v.1*Stream.Rill.rate p y)
theorem smooth_rate (p:Params) (T e:ℝ) {z:(Base×Base×ℝ)×ℝ} (hy:z.2≠0) (hu:0<z.1.1.1) (hq:0<p.q):
    ContinuousAt (fun x:(Base×Base×ℝ)×ℝ=>rateW (Stream.Rill.body p x.1.1) T e x.1.2.1 x.1.2.2 x.2) z:=by
  simp only [rateW,responseG,amount,Stream.Rill.weight,Stream.P,Rock.L,Stream.Rill.rate,Stream.Rill.total,Params.α,Params.β,Params.R,
    Params.xNull_eq,Stream.Rill.body,Stream.Rill.frame,Shelf.form,Params.t]
  fun_prop (disch:=positivity)
theorem smooth_val (p:Params) (T e:ℝ):Continuous (value p T e):=(value_reg p T).comp (continuous_const.prodMk continuous_id)
theorem Raises.near (w:Sun p) (h:Raises p T e d):∀ᶠr in 𝓝 d,Raises p T e r:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have he:Continuous (fun z:Base×ℝ=> wall p T e z.2):=by
    have hh:Continuous (fun z:Base×ℝ=>value p T e (Stream.Rill.read p,z.2)):=(smooth_val ..).comp (continuous_const.prodMk continuous_snd)
    simpa only [value,poly_base w,show (Stream.Rill.read p).1=p.A from rfl,wall] using hh
  by_cases hh:wall p T e y=0
  swap;exact (he.continuousAt.eventually_ne hh).mono (fun _ hu hv=>(hu hv).elim)
  have hn:y≠0:=by rintro rfl;exact (floor_zero w).ne' hh
  have hd:ContinuousAt (fun z:Base×ℝ=>responseG p (amount T e p.A,0) z.1 z.2) (d,y):=by
    unfold responseG Stream.P Rock.L Stream.Rill.rate Stream.Rill.weight;fun_prop (disch:=positivity)
  exact (hd.eventually_const_lt (h y hy hh)).mono (fun _ hs _=>hs)
theorem steps (h:Sun p) (w:Sun (Stream.Rill.body p u)) (hv:Soft (Stream.Rill.body p u) T e) (hg:Raises (Stream.Rill.body p u) T e d) (he:0≤e) (hp:0<d.1):
    ∀ᶠq:Base×ℝ in 𝓝 (u,0),0<q.2→Soft (Stream.Rill.body p q.1) T e→Solid (Stream.Rill.body p (q.1+q.2 • d)) T e:=by
  let F:=fun q:Base×ℝ=>q.1+q.2 • d
  have hc:Continuous F:=by unfold F;fun_prop
  have hP:0<u.1:=w.pos
  have hh:∀ᶠq:Base×ℝ in 𝓝 (u,0),∀y∈Icc (-1:ℝ) 0,
      0<value p T e (F q,y) ∨ y≠0∧0<rateW (Stream.Rill.body p q.1) T e d q.2 y:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    rcases (hv _ hy).eq_or_lt with ha|ha
    swap
    · have hi:Continuous (fun z:(Base×ℝ)×ℝ=>value p T e (F z.1,z.2)):=(smooth_val ..).comp ((hc.comp continuous_fst).prodMk continuous_snd)
      have ht:0<value p T e (F (u,0),y):=by simpa [F,wall_eq w] using ha
      exact ((hi.continuousAt (x:=((u,0),y))).eventually_const_lt ht).mono (fun _ hu=>.inl hu)
    have hy':y≠0:=by rintro rfl;exact (floor_zero w).ne ha
    have ht:ContinuousAt (fun z:(Base×ℝ)×ℝ=>rateW (Stream.Rill.body p z.1.1) T e d z.1.2 z.2) ((u,0),y):=
      (smooth_rate p T e (z:=((u,d,0),y)) hy' hP h.left).comp_of_eq
        (f:=fun z:(Base×ℝ)×ℝ=>((z.1.1,d,z.1.2),z.2)) (by fun_prop) rfl
    have hu:0<rateW (Stream.Rill.body p u) T e d 0 y:=by simpa [rateW] using hg _ hy ha.symm
    filter_upwards [continuousAt_snd.eventually_ne hy',ht.eventually_const_lt hu] with z hz hu
    exact .inr ⟨hz,hu⟩
  filter_upwards [hh,continuousAt_fst.fst.eventually_const_lt hP] with q hq hl ht hs y hy
  have hu:=sun h (u:=q.1) hl
  have hh:q.1.1<(F q).1:=lt_add_of_pos_right _ (mul_pos ht hp)
  have hw:=sun h (hl.trans hh)
  rcases hq _ hy with hV|⟨hy',hV⟩
  · exact (wall_eq hw).symm.trans_gt hV
  have hc:=poly_evol (Stream.Rill.body p q.1) (amount T e q.1.1,0) d (t:=q.2) hy'
  rw [Stream.Rill.line,read_body hu,form_poly (p:=Stream.Rill.body p q.1) (u:=F q) hw,Stream.Rill.bind] at hc
  have hb:0<Stream.Rill.floor (Stream.Rill.body p (F q)) (amount T e q.1.1,0) y:=hc.trans_gt
    (add_pos_of_nonneg_of_pos (hs _ hy) (mul_pos (mul_pos ht (sq_pos_of_ne_zero hy')) hV))
  unfold wall
  refine hb.trans_le ?_
  rw [floor_value hw hy',floor_value hw hy']
  simp only [Stream.Rill.weight,neg_zero,zero_mul,Real.exp_zero,mul_one]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (amount_down he hh.le) (sub_nonneg.mpr (hy.2.trans hw.pos.le))) _
end Tidepool

end Zephyr
end Chambers.Ascend.Dune

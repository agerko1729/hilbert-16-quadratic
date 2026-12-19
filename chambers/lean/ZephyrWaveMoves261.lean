import ZephyrWaveAdvance261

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
theorem moves (h:Sun p) (w:Sun (Stream.Rill.body p u)) (hv:Soft (Stream.Rill.body p u) T e) (hg:Raises (Stream.Rill.body p u) T e d) (he:0≤e) (hp:0<d.1):
    ∀ᶠq:(Base×Base)×ℝ in 𝓝 ((u,d),0),0<q.2→Soft (Stream.Rill.body p q.1.1) T e→Solid (Stream.Rill.body p (q.1.1+q.2 • q.1.2)) T e:=by
  let F:=fun q:(Base×Base)×ℝ=>q.1.1+q.2 • q.1.2
  have hc:Continuous F:=by unfold F;fun_prop
  have hP:0<u.1:=w.pos
  have hh:∀ᶠq:(Base×Base)×ℝ in 𝓝 ((u,d),0),∀y∈Icc (-1:ℝ) 0,
      0<value p T e (F q,y) ∨ y≠0∧0<rateW (Stream.Rill.body p q.1.1) T e q.1.2 q.2 y:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    rcases (hv _ hy).eq_or_lt with ha|ha
    swap
    · have hi:Continuous (fun z:((Base×Base)×ℝ)×ℝ=>value p T e (F z.1,z.2)):=(smooth_val ..).comp ((hc.comp continuous_fst).prodMk continuous_snd)
      have ht:0<value p T e (F ((u,d),0),y):=by simpa [F,wall_eq w] using ha
      exact ((hi.continuousAt (x:=(((u,d),0),y))).eventually_const_lt ht).mono (fun _ hu=>.inl hu)
    have hy':y≠0:=by rintro rfl;exact (floor_zero w).ne ha
    have ht:ContinuousAt (fun z:((Base×Base)×ℝ)×ℝ=>rateW (Stream.Rill.body p z.1.1.1) T e z.1.1.2 z.1.2 z.2) (((u,d),0),y):=
      (smooth_rate p T e (z:=((u,d,0),y)) hy' hP h.left).comp_of_eq
        (f:=fun z:((Base×Base)×ℝ)×ℝ=>((z.1.1.1,z.1.1.2,z.1.2),z.2)) (by fun_prop) rfl
    have hu:0<rateW (Stream.Rill.body p u) T e d 0 y:=by simpa [rateW] using hg _ hy ha.symm
    filter_upwards [continuousAt_snd.eventually_ne hy',ht.eventually_const_lt hu] with z hz hu
    exact .inr ⟨hz,hu⟩
  filter_upwards [hh,continuousAt_fst.fst.fst.eventually_const_lt hP,continuousAt_fst.snd.fst.eventually_const_lt hp] with q hq hl hp ht hs y hy
  have hu:=sun h (u:=q.1.1) hl
  have hh:q.1.1.1<(F q).1:=lt_add_of_pos_right _ (mul_pos ht hp)
  have hw:=sun h (hl.trans hh)
  rcases hq _ hy with hV|⟨hy',hV⟩
  · exact (wall_eq hw).symm.trans_gt hV
  have hc:=poly_evol (Stream.Rill.body p q.1.1) (amount T e q.1.1.1,0) q.1.2 (t:=q.2) hy'
  rw [Stream.Rill.line,read_body hu,form_poly (p:=Stream.Rill.body p q.1.1) (u:=F q) hw,Stream.Rill.bind] at hc
  have hb:0<Stream.Rill.floor (Stream.Rill.body p (F q)) (amount T e q.1.1.1,0) y:=hc.trans_gt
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

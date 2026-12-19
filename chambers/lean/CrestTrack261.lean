import CrestScene261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
variable {u:ℝ}

abbrev Pair:=Chart×Plane
def occurs (J:ℝ):Set (Pair×Plane):={w | (form w.1.1.1).saddleRange ∧
  (form w.1.1.1).field.eval w.1.2=0 ∧ w.1.1.2.2<w.1.2.2 ∧
  ∃ r≥J,∃ h:Cross (form w.1.1.1) w.1.1.2 r,w.2∈ringSet h}
def track (p:Params) (m s:Plane) (J:ℝ):Set Plane:={x | (((code p,m),s),x)∈closure (occurs J)}
theorem in_track (h:x∈track p m s J):∃ᶠ w in 𝓝 (((code p,m),s),x),w∈occurs J:=
  mem_closure_iff_frequently.mp h
theorem closed_track (p:Params) (m s:Plane) (J:ℝ):IsClosed (track p m s J):=
  isClosed_closure.preimage (continuous_const.prodMk continuous_id)
theorem track_ne (hm:m∈p.field.good) (hj:0<J) (h:x∈track p m s J):x≠0:=by
  rintro rfl
  obtain ⟨a,ha,hu⟩:=away hm.1 (FourCycles.good_det hm) hj
  have hc:Continuous (fun w:Pair×Plane=>euclid w.2):=by unfold euclid;fun_prop
  have he:euclid (0:Plane)<a:=by simpa [euclid] using ha
  apply in_track h
  filter_upwards [continuousAt_fst.fst.eventually hu,hc.continuousAt.eventually_lt_const he]
    with w hw hv hh
  obtain ⟨_,_,_,r,hr,H,hx⟩:=hh
  exact hv.not_ge (hw r hr H _ hx)
theorem track_turns (h:x∈track p m s J):Turns (central p m) x:=by
  let φ:=fun w:Pair×Plane=>(mid w.1.1,w.2)
  have hc:Continuous φ:=(mid_cont.comp continuous_fst.fst).prodMk continuous_snd
  have ht:occurs J⊆φ ⁻¹' {w:Coeff×Plane | Turns w.1 w.2}:=by
    rintro v ⟨_,_,_,r,_,H,hr⟩
    exact turns (ring_data H).1 (guard H) hr
  have hu:(((code p,m),s),x)∈closure (occurs J):=h
  have hg:=closure_minimal ht (closed_turns.preimage hc) hu
  exact hg
theorem container (hp:p.saddleRange) (hy:0<s.2) (hg:m.2<s.2):
    ∃ K:Set Plane, ∃ M,IsCompact K ∧ (∀ z∈K,0<z.2) ∧ ∀ᶠ w:Pair in 𝓝 ((code p,m),s),
    spread M w.2 w.1.2 ∧ ∀ x,(w,x)∈occurs J → x+w.1.2∈K ∧ spread M w.2 (x+w.1.2):=by
  obtain ⟨K,M,hK,hk,hh⟩:=tube hp hy
  have hc:ContinuousAt (fun w:Pair=> |tan w.2 w.1.2|) ((code p,m),s):=by
    have ha: s.2-m.2≠0:=(sub_pos.mpr hg).ne'
    unfold tan;fun_prop (disch:=assumption)
  let B:=|tan s m|+1
  refine ⟨K,max M B,hK,hk,?_⟩
  have hd:∀ᶠ w:Pair in 𝓝 ((code p,m),s),w.1.2.2<w.2.2:=continuousAt_fst.snd.snd.eventually_lt continuousAt_snd.snd hg
  filter_upwards [(continuousAt_fst.fst.prodMk continuousAt_snd).eventually hh,hc.eventually_lt_const
    (show |tan s m|<B from lt_add_one _),hd] with w hw he hg
  refine ⟨spread_iff.mpr ⟨hg,he.le.trans (le_max_right ..)⟩,?_⟩
  rintro x ⟨hr,hs,_,r,_,H,hx⟩
  obtain ⟨hz,hz',hm⟩:=hw _ H.L hr H.zero H.pos H.surrounds hs hg _ ((ring_iff H).mp hx)
  exact ⟨hz,spread_iff.mpr ⟨hz',hm.trans (le_max_left ..)⟩⟩
end Chambers.Crest
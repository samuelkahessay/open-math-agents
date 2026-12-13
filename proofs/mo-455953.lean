import OMAStatements.S_mo_455953

/-!
The shortest element missing from a comparison subgroup has to give
a face pairing. Indeed, a third site competing at its midpoint gives
a factorization into two shorter elements. The equality case needs
nonbranching only if lower-dimensional contacts are omitted.
-/

open OMA.S_mo_455953 Set TopologicalSpace
namespace OMA.P_mo_455953

universe u v
variable {G : Type u} [Group G] {X : Type v} [MetricSpace X]
  [MulAction G X] [IsIsometricSMul G X]

variable {R : ℝ} {o x : X} {H K : Subgroup G} {strict : Bool}

omit [IsIsometricSMul G X] in
lemma nearby {g : G} (hx : dist x o ≤ R) (hg : dist x (g • o) ≤ dist x o) :
    g ∈ moves o R := by
  change dist o (g • o) ≤ 2 * R
  linarith [dist_triangle o x (g • o), dist_comm o x]

omit [IsIsometricSMul G X] in
lemma region_mono (ha : agree (moves o R) H K) :
    region o R H ⊆ region o R K := by
  rintro x ⟨hx, h⟩
  refine ⟨hx, fun g hg => ?_⟩
  by_contra! hlt
  exact hlt.not_ge (h g ((ha g (nearby hx hlt.le)).mpr hg))

omit [IsIsometricSMul G X] in
lemma pair_mono (ha : agree (moves o R) H K) :
    pairings strict o R H ⊆ pairings strict o R K := by
  rintro g ⟨hg, hne, x, hx, he, hs⟩
  refine ⟨(ha g (nearby hx.1 he.le)).mp hg, hne, x, region_mono ha hx, he, ?_⟩
  intro st h hh h1 h2
  by_contra! le
  exact (hs st h ((ha h (nearby hx.1 le)).mpr hh) h1 h2).not_ge le

lemma recover (proper : (moves (G := G) o R).Finite)
    (free : Function.Injective (fun g : G => g • o))
    (mid : ∀ x y : X, ∃ m, dist m x = dist x y / 2 ∧ dist m y = dist x y / 2)
    (sharp : strict = true → Sharp X)
    (hp : pairings strict o R H ⊆ pairings strict o R K) :
    ∀ g ∈ moves o R, g ∈ H → g ∈ K := by
  classical
  intro a ha haH
  by_contra haK
  let bad : Set G := {g | g ∈ moves o R ∧ g ∈ H ∧ g ∉ K}
  have hf : bad.Finite := proper.subset (fun _ h => h.1)
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image hf.toFinset
    (fun g : G => dist o (g • o)) ⟨a, hf.mem_toFinset.mpr ⟨ha, haH, haK⟩⟩
  obtain ⟨hgR, hgH, hgK⟩ := hf.mem_toFinset.mp hg
  change dist o (g • o) ≤ 2 * R at hgR
  have short (h : G) (hh : h ∈ H) (hlt : dist o (h • o) < dist o (g • o)) : h ∈ K := by
    by_contra hn
    exact hlt.not_ge (hmin h (hf.mem_toFinset.mpr ⟨hlt.le.trans hgR, hh, hn⟩))
  obtain ⟨m, hmo, hmg⟩ := mid o (g • o)
  have split (h : G) (hh : h ∈ H)
      (ha : dist o (h • o) < dist o (g • o))
      (hb : dist (g • o) (h • o) < dist o (g • o)) : False := by
    have hd : dist o ((h⁻¹ * g) • o) = dist (h • o) (g • o) := by
      rw [← (isometry_smul X h).dist_eq o ((h⁻¹ * g) • o)]
      rw [← mul_smul, mul_inv_cancel_left]
    have h2 := short (h⁻¹ * g) (H.mul_mem (H.inv_mem hh) hgH)
      (by rw [hd, dist_comm (h • o)]; exact hb)
    exact hgK (by simpa only [mul_inv_cancel_left] using K.mul_mem (short h hh ha) h2)
  have hm : m ∈ region o R H := by
    refine ⟨by linarith, fun h hh => ?_⟩
    by_contra! hlt
    exact split h hh (by linarith [dist_triangle o m (h • o), dist_comm o m])
      (by linarith [dist_triangle (g • o) m (h • o), dist_comm (g • o) m])
  apply hgK
  suffices g ∈ pairings strict o R H from (hp this).1
  refine ⟨hgH, fun h => hgK (h.symm ▸ K.one_mem), m, hm, hmg.trans hmo.symm, ?_⟩
  intro st h hh hn he
  by_contra! hle
  apply split h hh
  · refine lt_of_le_of_ne (by linarith [dist_triangle o m (h • o), dist_comm o m]) ?_
    exact fun hEq => he (free (sharp st o (g • o) m (h • o) hmo hmg
      (hle.trans hmo.le) hEq))
  · refine lt_of_le_of_ne
      (by linarith [dist_triangle (g • o) m (h • o), dist_comm (g • o) m]) ?_
    intro hEq
    apply hn
    apply free
    change h • o = (1 : G) • o
    rw [one_smul]
    apply sharp st (g • o) o m (h • o) <;> rw [dist_comm (g • o) o] <;> linarith

omit [IsIsometricSMul G X] in
lemma topology_eq (proper : ∀ r : ℝ, (moves (G := G) o r).Finite)
    (data : ∀ (r : ℝ) (A B : Subgroup G),
      (agree (moves o r) A B ↔ pairings strict o r A = pairings strict o r B) ∧
      (agree (moves o r) A B → region o r A = region o r B)) :
    geometric G = polyhedral strict o := by
  have eq (A : Subgroup G) (r : ℝ) :
      {B | region o r A = region o r B ∧ pairings strict o r A = pairings strict o r B}
        = {B | agree (moves o r) A B} := by
    ext B
    exact ⟨fun h => (data r A B).1.mpr h.2,
      fun h => ⟨(data r A B).2 h, (data r A B).1.mp h⟩⟩
  apply le_antisymm
  · apply le_generateFrom
    rintro _ ⟨H, r, rfl⟩
    rw [eq]
    exact isOpen_generateFrom_of_mem ⟨H, moves o r, proper r, rfl⟩
  · apply le_generateFrom
    rintro _ ⟨H, s, hs, rfl⟩
    obtain ⟨r, hr⟩ := (hs.image (fun g => dist o (g • o) / 2)).bddAbove
    have sub : s ⊆ moves o r := by
      intro g hg
      have h : dist o (g • o) / 2 ≤ r := hr (mem_image_of_mem _ hg)
      change dist o (g • o) ≤ 2 * r
      linarith
    let _ : TopologicalSpace (Subgroup G) := polyhedral strict o
    apply isOpen_iff_forall_mem_open.mpr
    intro K hK
    refine ⟨{L | agree (moves o r) K L}, ?_, ?_, fun _ _ => Iff.rfl⟩
    · intro L hL g hg
      exact (hK g hg).trans (hL g (sub hg))
    · exact isOpen_generateFrom_of_mem ⟨K, r, (eq K r).symm⟩

end OMA.P_mo_455953

open OMA.P_mo_455953

theorem OMA.solution : type_of% @OMA.S_mo_455953.main := by
  intro G _ X _ _ _ o proper free mid strict sharp
  have data (R : ℝ) (H K : Subgroup G) :
      (agree (moves o R) H K ↔ pairings strict o R H = pairings strict o R K) ∧
      (agree (moves o R) H K → region o R H = region o R K) := by
    have rev (ha : agree (moves o R) H K) : agree (moves o R) K H :=
      fun g hg => (ha g hg).symm
    refine ⟨⟨fun ha => Subset.antisymm (pair_mono ha) (pair_mono (rev ha)), ?_⟩,
      fun ha => Subset.antisymm (region_mono ha) (region_mono (rev ha))⟩
    intro e g hg
    exact ⟨recover (proper R) free mid sharp e.subset g hg,
      recover (proper R) free mid sharp e.symm.subset g hg⟩
  have et := topology_eq proper data
  exact ⟨data, et, congrArg (@borel (Subgroup G)) et⟩


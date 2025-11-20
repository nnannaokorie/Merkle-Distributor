;; AIRDROP SMART CONTRACT - ENHANCED REFACTORED VERSION
;; Enables efficient token distribution to multiple recipients with Merkle proof verification
;; Supports batch operations and authorization management

;; ERROR CONSTANTS
(define-constant ERR-UNAUTHORIZED-OWNER-ACCESS (err u100))
(define-constant ERR-UNAUTHORIZED-DISTRIBUTOR-ACCESS (err u101))
(define-constant ERR-INVALID-TOKEN-AMOUNT (err u102))
(define-constant ERR-INSUFFICIENT-CONTRACT-BALANCE (err u103))
(define-constant ERR-AIRDROP-ALREADY-CLAIMED (err u104))
(define-constant ERR-AIRDROP-CAMPAIGN-INACTIVE (err u105))
(define-constant ERR-INVALID-RECIPIENT-PRINCIPAL (err u106))
(define-constant ERR-BATCH-SIZE-LIMIT-EXCEEDED (err u107))
(define-constant ERR-AIRDROP-CAMPAIGN-EXPIRED (err u108))
(define-constant ERR-INVALID-MERKLE-TREE-PROOF (err u109))
(define-constant ERR-TOKEN-TRANSFER-EXECUTION-FAILED (err u110))
(define-constant ERR-TOKEN-CONTRACT-NOT-CONFIGURED (err u111))
(define-constant ERR-INVALID-DURATION (err u112))
(define-constant ERR-INVALID-MERKLE-ROOT (err u113))
(define-constant ERR-INVALID-PRINCIPAL (err u114))
(define-constant ERR-CAMPAIGN-ALREADY-ACTIVE (err u115))
(define-constant ERR-INTEGER-OVERFLOW (err u116))
(define-constant ERR-TOKEN-NOT-WHITELISTED (err u117))

;; CONTRACT CONFIGURATION CONSTANTS
(define-constant CONTRACT-OWNER tx-sender)
(define-constant MAX-BATCH-PROCESSING-SIZE u100)
(define-constant CAMPAIGN-DURATION-IN-BLOCKS u144) ;; Approximately 24 hours in blocks
(define-constant DISTRIBUTION-BATCH-LIMIT u50)
(define-constant MERKLE-PROOF-MAXIMUM-DEPTH u10)
(define-constant MIN-CAMPAIGN-DURATION u1)
(define-constant MAX-CAMPAIGN-DURATION u52560) ;; Approximately 1 year in blocks
(define-constant EMPTY-MERKLE-ROOT 0x0000000000000000000000000000000000000000000000000000000000000000)

;; CONTRACT STATE VARIABLES
(define-data-var campaign-active-status bool false)
(define-data-var campaign-starting-block uint u0)
(define-data-var campaign-ending-block uint u0)
(define-data-var total-allocation-pool uint u0)
(define-data-var total-tokens-distributed uint u0)
(define-data-var merkle-root-hash (buff 32) 0x)

;; SIP-010 TOKEN STANDARD TRAIT DEFINITION
(define-trait sip010-fungible-token-trait
  (
    (transfer (uint principal principal (optional (buff 34))) (response bool uint))
    (get-name () (response (string-ascii 32) uint))
    (get-symbol () (response (string-ascii 10) uint))
    (get-decimals () (response uint uint))
    (get-balance (principal) (response uint uint))
    (get-total-supply () (response uint uint))
    (get-token-uri () (response (optional (string-utf8 256)) uint))
  )
)

;; DATA STORAGE MAPS
(define-map recipient-token-allocations principal uint)
(define-map claim-status-by-recipient principal bool)
(define-map authorized-distributors principal bool)
(define-map whitelisted-token-contracts principal bool)

;; READ-ONLY QUERY FUNCTIONS

(define-read-only (get-campaign-status)
  {
    is-active: (var-get campaign-active-status),
    start-block: (var-get campaign-starting-block),
    end-block: (var-get campaign-ending-block),
    total-allocation: (var-get total-allocation-pool),
    total-distributed: (var-get total-tokens-distributed),
    remaining-tokens: (- (var-get total-allocation-pool) (var-get total-tokens-distributed))
  }
)

(define-read-only (get-allocation-for-recipient (recipient principal))
  (default-to u0 (map-get? recipient-token-allocations recipient))
)

(define-read-only (has-recipient-claimed (recipient principal))
  (default-to false (map-get? claim-status-by-recipient recipient))
)

(define-read-only (is-campaign-currently-active)
  (and 
    (var-get campaign-active-status)
    (>= stacks-block-height (var-get campaign-starting-block))
    (<= stacks-block-height (var-get campaign-ending-block))
  )
)

(define-read-only (is-authorized-distributor (distributor principal))
  (default-to false (map-get? authorized-distributors distributor))
)

(define-read-only (get-current-merkle-root)
  (var-get merkle-root-hash)
)

(define-read-only (get-remaining-allocation)
  (- (var-get total-allocation-pool) (var-get total-tokens-distributed))
)

(define-read-only (is-token-whitelisted (token-contract principal))
  (default-to false (map-get? whitelisted-token-contracts token-contract))
)

;; PRIVATE UTILITY FUNCTIONS

(define-private (is-contract-owner)
  (is-eq tx-sender CONTRACT-OWNER)
)

(define-private (is-valid-principal (principal-to-check principal))
  (not (is-eq principal-to-check (as-contract tx-sender)))
)

(define-private (is-valid-duration (duration uint))
  (and 
    (>= duration MIN-CAMPAIGN-DURATION)
    (<= duration MAX-CAMPAIGN-DURATION)
  )
)

(define-private (is-valid-merkle-root (root (buff 32)))
  (not (is-eq root EMPTY-MERKLE-ROOT))
)

(define-private (safe-add (value-a uint) (value-b uint))
  (let ((sum (+ value-a value-b)))
    (if (>= sum value-a)
      (ok sum)
      ERR-INTEGER-OVERFLOW
    )
  )
)

(define-private (verify-merkle-proof (leaf-hash (buff 32)) (proof-path (list 10 (buff 32))) (root-hash (buff 32)))
  (let ((computed-hash (fold compute-parent-hash proof-path leaf-hash)))
    (is-eq computed-hash root-hash)
  )
)

(define-private (compute-parent-hash (sibling-hash (buff 32)) (current-hash (buff 32)))
  ;; Standard Merkle tree implementation: always place smaller hash first for deterministic ordering
  (if (is-hash-less-than current-hash sibling-hash)
    (keccak256 (concat current-hash sibling-hash))
    (keccak256 (concat sibling-hash current-hash))
  )
)

(define-private (is-hash-less-than (hash-a (buff 32)) (hash-b (buff 32)))
  ;; Lexicographic comparison using first 8 bytes converted to unsigned integer
  (let ((first-bytes-a (unwrap-panic (as-max-len? (unwrap-panic (slice? hash-a u0 u8)) u8)))
        (first-bytes-b (unwrap-panic (as-max-len? (unwrap-panic (slice? hash-b u0 u8)) u8))))
    (< (buff-to-uint-be first-bytes-a) (buff-to-uint-be first-bytes-b))
  )
)

(define-private (is-valid-result (result bool))
  result
)

;; OWNER-ONLY ADMINISTRATIVE FUNCTIONS

(define-public (whitelist-token-contract (token-contract principal))
  (begin
    (asserts! (is-contract-owner) ERR-UNAUTHORIZED-OWNER-ACCESS)
    (asserts! (is-valid-principal token-contract) ERR-INVALID-PRINCIPAL)
    
    (ok (map-set whitelisted-token-contracts token-contract true))
  )
)

(define-public (remove-token-from-whitelist (token-contract principal))
  (begin
    (asserts! (is-contract-owner) ERR-UNAUTHORIZED-OWNER-ACCESS)
    (asserts! (is-valid-principal token-contract) ERR-INVALID-PRINCIPAL)
    
    (ok (map-delete whitelisted-token-contracts token-contract))
  )
)

(define-public (initialize-campaign (allocation-amount uint) (duration-blocks uint) (root-hash (buff 32)))
  (begin
    (asserts! (is-contract-owner) ERR-UNAUTHORIZED-OWNER-ACCESS)
    (asserts! (> allocation-amount u0) ERR-INVALID-TOKEN-AMOUNT)
    (asserts! (not (var-get campaign-active-status)) ERR-CAMPAIGN-ALREADY-ACTIVE)
    (asserts! (is-valid-duration duration-blocks) ERR-INVALID-DURATION)
    (asserts! (is-valid-merkle-root root-hash) ERR-INVALID-MERKLE-ROOT)
    
    ;; Safely calculate end block with overflow check
    (let ((end-block-result (safe-add stacks-block-height duration-blocks)))
      (asserts! (is-ok end-block-result) ERR-INTEGER-OVERFLOW)
      
      (var-set campaign-active-status true)
      (var-set campaign-starting-block stacks-block-height)
      (var-set campaign-ending-block (unwrap-panic end-block-result))
      (var-set total-allocation-pool allocation-amount)
      (var-set total-tokens-distributed u0)
      (var-set merkle-root-hash root-hash)
      
      (ok true)
    )
  )
)

(define-public (authorize-distributor (distributor principal))
  (begin
    (asserts! (is-contract-owner) ERR-UNAUTHORIZED-OWNER-ACCESS)
    (asserts! (is-valid-principal distributor) ERR-INVALID-PRINCIPAL)
    (asserts! (not (is-eq distributor CONTRACT-OWNER)) ERR-INVALID-PRINCIPAL)
    
    (ok (map-set authorized-distributors distributor true))
  )
)

(define-public (revoke-distributor (distributor principal))
  (begin
    (asserts! (is-contract-owner) ERR-UNAUTHORIZED-OWNER-ACCESS)
    (asserts! (is-valid-principal distributor) ERR-INVALID-PRINCIPAL)
    
    (ok (map-delete authorized-distributors distributor))
  )
)

(define-public (set-allocations-batch (allocation-list (list 100 {recipient: principal, amount: uint})))
  (begin
    (asserts! (or (is-contract-owner) (is-authorized-distributor tx-sender)) ERR-UNAUTHORIZED-DISTRIBUTOR-ACCESS)
    (asserts! (<= (len allocation-list) MAX-BATCH-PROCESSING-SIZE) ERR-BATCH-SIZE-LIMIT-EXCEEDED)
    
    (let ((results (map set-single-allocation allocation-list)))
      (if (is-eq (len (filter is-valid-result results)) (len allocation-list))
        (ok true)
        ERR-INVALID-TOKEN-AMOUNT
      )
    )
  )
)

(define-public (emergency-pause-campaign)
  (begin
    (asserts! (is-contract-owner) ERR-UNAUTHORIZED-OWNER-ACCESS)
    (var-set campaign-active-status false)
    (ok true)
  )
)

(define-public (withdraw-remaining-tokens (token-contract <sip010-fungible-token-trait>))
  (begin
    (asserts! (is-contract-owner) ERR-UNAUTHORIZED-OWNER-ACCESS)
    (asserts! (not (is-campaign-currently-active)) ERR-AIRDROP-CAMPAIGN-INACTIVE)
    (asserts! (is-token-whitelisted (contract-of token-contract)) ERR-TOKEN-NOT-WHITELISTED)
    
    (let (
      (contract-balance-result (contract-call? token-contract get-balance (as-contract tx-sender)))
    )
      (match contract-balance-result
        balance-success
          (if (> balance-success u0)
            (as-contract (contract-call? token-contract transfer balance-success tx-sender CONTRACT-OWNER none))
            (ok true)
          )
        balance-error (ok true)
      )
    )
  )
)

;; PUBLIC USER CLAIM FUNCTIONS

(define-public (claim-tokens (token-contract <sip010-fungible-token-trait>))
  (let (
    (claimer tx-sender)
    (allocation (get-allocation-for-recipient claimer))
  )
    (asserts! (is-campaign-currently-active) ERR-AIRDROP-CAMPAIGN-INACTIVE)
    (asserts! (> allocation u0) ERR-INVALID-TOKEN-AMOUNT)
    (asserts! (not (has-recipient-claimed claimer)) ERR-AIRDROP-ALREADY-CLAIMED)
    (asserts! (is-token-whitelisted (contract-of token-contract)) ERR-TOKEN-NOT-WHITELISTED)
    
    ;; Check allocation with overflow protection
    (let ((new-total-result (safe-add (var-get total-tokens-distributed) allocation)))
      (asserts! (is-ok new-total-result) ERR-INTEGER-OVERFLOW)
      (asserts! (<= (unwrap-panic new-total-result) (var-get total-allocation-pool)) ERR-INSUFFICIENT-CONTRACT-BALANCE)
      
      ;; Record claim status
      (map-set claim-status-by-recipient claimer true)
      
      ;; Update total distributed amount
      (var-set total-tokens-distributed (unwrap-panic new-total-result))
      
      ;; Execute token transfer
      (match (as-contract (contract-call? token-contract transfer allocation tx-sender claimer none))
        success (ok allocation)
        error ERR-TOKEN-TRANSFER-EXECUTION-FAILED
      )
    )
  )
)

(define-public (claim-tokens-with-proof (token-contract <sip010-fungible-token-trait>) (amount uint) (proof (list 10 (buff 32))))
  (let (
    (claimer tx-sender)
    (leaf (keccak256 (concat (unwrap-panic (to-consensus-buff? claimer)) (unwrap-panic (to-consensus-buff? amount)))))
  )
    (asserts! (is-campaign-currently-active) ERR-AIRDROP-CAMPAIGN-INACTIVE)
    (asserts! (> amount u0) ERR-INVALID-TOKEN-AMOUNT)
    (asserts! (not (has-recipient-claimed claimer)) ERR-AIRDROP-ALREADY-CLAIMED)
    (asserts! (verify-merkle-proof leaf proof (var-get merkle-root-hash)) ERR-INVALID-MERKLE-TREE-PROOF)
    (asserts! (is-token-whitelisted (contract-of token-contract)) ERR-TOKEN-NOT-WHITELISTED)
    
    ;; Check allocation with overflow protection
    (let ((new-total-result (safe-add (var-get total-tokens-distributed) amount)))
      (asserts! (is-ok new-total-result) ERR-INTEGER-OVERFLOW)
      (asserts! (<= (unwrap-panic new-total-result) (var-get total-allocation-pool)) ERR-INSUFFICIENT-CONTRACT-BALANCE)
      
      ;; Record claim status
      (map-set claim-status-by-recipient claimer true)
      
      ;; Update total distributed amount
      (var-set total-tokens-distributed (unwrap-panic new-total-result))
      
      ;; Execute token transfer
      (match (as-contract (contract-call? token-contract transfer amount tx-sender claimer none))
        success (ok amount)
        error ERR-TOKEN-TRANSFER-EXECUTION-FAILED
      )
    )
  )
)

(define-public (distribute-tokens-batch (token-contract <sip010-fungible-token-trait>) (distribution-list (list 50 {recipient: principal, amount: uint})))
  (begin
    (asserts! (or (is-contract-owner) (is-authorized-distributor tx-sender)) ERR-UNAUTHORIZED-DISTRIBUTOR-ACCESS)
    (asserts! (is-campaign-currently-active) ERR-AIRDROP-CAMPAIGN-INACTIVE)
    (asserts! (<= (len distribution-list) DISTRIBUTION-BATCH-LIMIT) ERR-BATCH-SIZE-LIMIT-EXCEEDED)
    (asserts! (is-token-whitelisted (contract-of token-contract)) ERR-TOKEN-NOT-WHITELISTED)
    
    (let ((final-state (fold process-distribution distribution-list {token: token-contract, result: (ok u0)})))
      (get result final-state)
    )
  )
)

;; PRIVATE HELPER FUNCTIONS

(define-private (set-single-allocation (allocation-data {recipient: principal, amount: uint}))
  (let (
    (recipient (get recipient allocation-data))
    (amount (get amount allocation-data))
  )
    (if (and (> amount u0) (is-valid-principal recipient))
      (begin
        (map-set recipient-token-allocations recipient amount)
        true
      )
      false
    )
  )
)

(define-private (process-distribution 
  (distribution-data {recipient: principal, amount: uint}) 
  (state {token: <sip010-fungible-token-trait>, result: (response uint uint)})
)
  (let (
    (recipient (get recipient distribution-data))
    (amount (get amount distribution-data))
    (token-contract (get token state))
    (previous-result (get result state))
  )
    (if (is-ok previous-result)
      (if (and 
            (> amount u0)
            (is-valid-principal recipient)
            (not (has-recipient-claimed recipient))
          )
        (match (safe-add (var-get total-tokens-distributed) amount)
          new-total
            (if (<= new-total (var-get total-allocation-pool))
              (begin
                ;; Record claim status
                (map-set claim-status-by-recipient recipient true)
                
                ;; Update total distributed amount
                (var-set total-tokens-distributed new-total)
                
                ;; Execute token transfer
                (match (as-contract (contract-call? token-contract transfer amount tx-sender recipient none))
                  success {token: token-contract, result: (ok new-total)}
                  error {token: token-contract, result: ERR-TOKEN-TRANSFER-EXECUTION-FAILED}
                )
              )
              state
            )
          overflow-error {token: token-contract, result: ERR-INTEGER-OVERFLOW}
        )
        state
      )
      state
    )
  )
)

;; CONTRACT INITIALIZATION
(begin
  (map-set authorized-distributors CONTRACT-OWNER true)
)